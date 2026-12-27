/- The byte vectors used by SHA-2 also handle empty and sub-eight-byte
   fragments. The first allocation is at least eight; later reallocations
   double the capacity or cover the requested size, whichever is larger. -/
import HarnessX86.Append
import HarnessX86.QMove
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Buffer
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

structure BufferAt (m : Memory) (d origin ptr cap off : Nat) (xs : Bytes) (extra : Nat) : Prop where
  vec : Vec m d ptr cap off xs
  pool : Pool m off
  start : origin≤off
  first : 0<cap → Arena.base+origin≤ptr
  fits : xs.length+extra≤cap
  size : cap≤2*(xs.length+extra)+8
  cost : off≤origin+2*cap

variable {extra : Nat}

theorem empty (p : Pool m off) (h : m.readLE d 8=0) (a : m.readLE (d+8) 8=1)
    (b : m.readLE (d+16) 8=0) : BufferAt m d off 1 0 off [] 0 :=
  ⟨⟨h,a,b,rfl,by simp,by decide,by omega⟩,p,by omega,by omega,by simp,by omega,by omega⟩

theorem BufferAt.bound (h : BufferAt m d origin ptr cap off xs extra) :
    off≤origin+4*(xs.length+extra)+16 := by have := h.size;have := h.cost;omega

theorem BufferAt.range (h : BufferAt m d origin ptr cap off xs extra) (p : 0<cap) :
    Arena.base+origin≤ptr ∧ ptr+cap≤Arena.base+off ∧ ptr+cap≤cursor := by
  have := h.vec.right h.pool p
  have := h.first p
  omega

theorem BufferAt.more (b : BufferAt m d origin ptr cap off xs 0)
    (fits : xs.length+n≤cap) : BufferAt m d origin ptr cap off xs n :=
  ⟨b.vec,b.pool,b.start,b.first,fits,by have := b.size;omega,b.cost⟩

theorem BufferAt.pass (b : BufferAt m d origin ptr cap off xs extra) (f : MemFrame m m1 rs)
    (hd : Outside d 24 rs) (buf : 0<cap → Outside ptr xs.length rs)
    (p : Pool m1 off) : BufferAt m1 d origin ptr cap off xs extra := by
  have v : Vec m1 d ptr cap off xs := by
    by_cases h : 0<cap
    · exact b.vec.frame f hd (buf h)
    have := b.vec.fits
    refine ⟨(f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.head,
      (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.pointer,
      (f.readLE _ _ (hd.of_sub (by omega) (by omega))).trans b.vec.len,?_,b.vec.fits,b.vec.addr,b.vec.prior⟩
    rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)];rfl
  exact ⟨v,p,b.start,b.first,b.fits,b.size,b.cost⟩

theorem floor : 0x227db0≤Arena.base ∧ cursor+8≤bssEnd ∧ cursor<2^47 ∧ Arena.base+limit=cursor :=
  by decide

def touched (sp d origin : Nat) := [(sp-120,sp),(d,d+24),(Arena.base+origin,cursor+8)]

theorem grow (b : BufferAt s.mem d origin ptr cap off xs 0) (q : Method) (n len add ret : Nat)
    (kind : q=.one8 ∧ n=1 ∧ len=0 ∧ add=0 ∨ q=.reserve8 ∧ len=xs.length ∧ add=n)
    (need : cap<xs.length+n) (budget : origin+4*(xs.length+n)+16≤limit)
    (pc : t.rip=BitVec.ofNat 64 q.entry) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d) (arg : q.args t len add)
    (lo : bssEnd+120≤sp) (a : sp≤d) (hi : d+24≤2^47)
    (hw : s.mem.accessible (sp-120) 120 true) (hd : s.mem.accessible d 24 true)
    (hr : ret<2^47) (mt : t.mem=s.mem.writeLE (sp-8) 8 ret) :
    let c := q.alloc cap (len+add)
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧ MemFrame s.mem u.mem (touched sp d origin) ∧
      BufferAt u.mem d origin (Arena.base+off) c (off+c) xs n := by
  intro c
  have hr0 := b.cost
  have hb := b.start
  have le := b.vec.fits
  obtain ⟨bot,edge,_,top⟩ := floor
  have k : q=.one8 ∨ q=.reserve8 := kind.imp And.left And.left
  have fits : xs.length+n≤c ∧ 2*cap≤c ∧ c≤2*(xs.length+n)+8 := by
    unfold c Method.alloc
    rcases kind with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp [Method.minCap] <;> omega
  have ft : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have v := b.pass ft (by simp;omega) (fun h => by have := b.range h;simp;omega)
    (b.pool.pass ft (by simp;omega) (by simp;omega))
  refine (Arena.grow t q sp d ptr cap len add off ret xs k pc h4 h7 arg v.pool v.vec lo a hi
    ((ft.accessible _ _ _).trans hw) ((ft.accessible _ _ _).trans hd) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) (by change off+c≤limit;omega)).mono ?_
  rintro u ⟨u4,gu,pu,fu,vu⟩
  exact ⟨u4,gu,ft.trans fu (by simp [updated,touched];intros;omega),vu,pu,by omega,by omega,
    fits.1,fits.2.2,by omega⟩

end Sha.Buffer
end HarnessX86.Process
