import HarnessX86.OSpills
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem remSmall (h : Real q) (e : Space q z m) : z.rem<128 := by
  have := (shape h).width;have := e.diff;omega

theorem reserveSource (h : Real q) (e : Space q z s.mem)
    (b : data q z s.mem 1 0 z.origin [] 0) (bk : backup q z t0 s.mem)
    (sum : tally q z s.mem z.used) (p : srcSlot q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.copy) (reg : front q z t0 s) (nz : 0<z.rem) :
    ReachesRet image (BitVec.ofNat 64 q.rs) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ mid q z t0 t ∧ Track q z t0 t.mem ∧
      MemFrame s.mem t.mem (footprint q z) ∧
      ∃ ptr cap off, data q z t.mem ptr cap off [] z.rem := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  have len := e.countOk
  have sr := e.headroom
  have budget := e.budget
  have top := remSmall h e
  obtain ⟨a,d,ds⟩ := e.place l
  refine chain ((requests h).1 s t0 z pc reg p (by omega) top (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,ta,gt,mt⟩
  let v := {s with mem:=partM q z s.mem}
  obtain ⟨f,vk,fv⟩ := part_ok h e b bk sum
  have ev := e.pass f
  refine (Buffer.grow (s:=v) fv .reserve8 z.rem 0 z.rem q.rs (Or.inr ⟨rfl,rfl,rfl⟩)
    (by simp [nz]) (by simp;omega) tp t4 t7 ta lo a d (ev.wr (by omega) (by omega))
    (ev.desc l) l.addr.1 mt).mono ?_
  rintro u ⟨u4,gu,fu,vu⟩
  have f' := fu.mono (rs':=side q z) (by simp [side,touched];intros;omega)
  exact ⟨u4,gt.pass gu,vk.pass h ev f',f.trans (sideWide h f') (fun _ _ o => ⟨o,o⟩),_,_,_,vu⟩

def copied (z : Job) (ptr : Nat) := [(z.sp-8,z.sp),(ptr,ptr+z.rem)]

theorem transfer (h : Real q) (e : Space q z s.mem)
    (b : data q z s.mem ptr cap off [] z.rem) (nz : 0<z.rem)
    (pc : t.rip=0x205990#64) (t4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (t7 : t.regs 7=BitVec.ofNat 64 ptr) (t6 : t.regs 6=BitVec.ofNat 64 z.endPtr)
    (t2 : t.regs 2=BitVec.ofNat 64 z.rem) (mt : t.mem=s.mem.writeLE (z.sp-8) 8 q.rc) :
    ReachesRet image (BitVec.ofNat 64 q.rc) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧ MemFrame s.mem u.mem (copied z ptr) ∧
      outBytes u.mem ptr z.rem=suffix z s.mem := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  have fit : z.rem≤cap := by simpa using b.fits
  have right := b.range (by omega)
  have len := e.countOk
  have sr := e.headroom
  have a := e.sep
  have b0 := e.left
  obtain ⟨_,ce,_,_⟩ := Buffer.floor
  have ee : z.endPtr+z.rem=z.a+z.len := by unfold Job.endPtr Job.rem;omega
  have wr := b.rangeWrite nz
  simp only [List.length_nil,Nat.add_zero] at wr
  refine (move s t z.sp ptr z.endPtr z.rem q.rc pc t4 t7 t6 t2 mt (by omega) (by omega) l.addr.2.1
    (by omega) (by unfold Job.endPtr Job.rem;omega) (by unfold Job.endPtr Job.rem;omega)
    (by omega) (by unfold Job.endPtr at ee ⊢;omega) wr
    (accessible_mono _ e.src (by unfold Job.endPtr;omega) (by unfold Job.endPtr Job.rem;omega))
    (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,_,rest⟩;exact ⟨u4,rest⟩

theorem closeData (h : Real q) (e : Space q z m) (b : data q z m ptr cap off [] z.rem)
    (nz : 0<z.rem) (bk : Track q z t0 m) (slot : secondMem q z m ptr)
    (f : MemFrame m m1 (copied z ptr)) :
    MemFrame m m1 (side q z) ∧ data q z m1 ptr cap off [] z.rem ∧
    Track q z t0 m1 ∧ secondMem q z m1 ptr := by
  have lo := e.lo
  have fit : z.rem≤cap := by simpa using b.fits
  have right := b.range (by omega)
  obtain ⟨a,ce,_,_⟩ := Buffer.floor
  have g := f.mono (rs':=side q z) (by simp [copied,side];intros;omega)
  refine ⟨g,b.pass f ?_ ?_ (b.pool.pass f ?_ ?_),bk.pass h e g,?_⟩
  · simp [copied,Kind.d];omega
  · simp [copied];omega
  · simp [copied];omega
  · simp [copied];omega
  · unfold secondMem at slot ⊢
    split at slot <;> rename_i w
    · rw [ite_eq_left w]
      exact ⟨(f.readLE _ _ (by simp [copied];omega)).trans slot.1,
        (f.readLE _ _ (by simp [copied];omega)).trans slot.2⟩
    · rw [ite_eq_right w];trivial

end Sha.Tail
end HarnessX86.Process
