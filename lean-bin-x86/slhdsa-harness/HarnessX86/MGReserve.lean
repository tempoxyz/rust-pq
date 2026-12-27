import HarnessX86.OHash
import HarnessX86.QMove
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Scratch
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

/- Common call rules for the Rust Vec and memcpy sites in the message
   hash and the signing randomizer. The footprint starts at the *current*
   cursor; this also preserves live vectors earlier in the arena. -/
structure Space (sp h : Nat) (m : Memory) : Prop where
  low : bssEnd+1816≤sp
  high : sp+h≤2^47
  align : sp%16=0
  stack : m.accessible (sp-1816) (1816+h) true
  rom : Constants m

theorem Space.wr (e : Space sp h m) (l : sp-1816≤a) (r : a+n≤sp+h) :
    m.accessible a n true := accessible_mono _ e.stack l (by have := e.low;omega)

theorem Space.pass (e : Space sp h m) (f : MemFrame m m1 rs) (o : Outside 0x200000 0x27db0 rs) :
    Space sp h m1 := ⟨e.low,e.high,e.align,(f.accessible _ _ _).trans e.stack,e.rom.pass f o⟩

theorem Space.zone (e : Space sp h m) (f : MemFrame m m1 rs)
    (o : Outside 0x200000 0x27db0 rs) (p : Pool m off) (pc : Outside cursor 8 rs) :
    Space sp h m1 ∧ Pool m1 off :=
  ⟨e.pass f o,p.pass f (o.of_sub (by decide) (by decide)) pc⟩

def request (t : State) (sp d used add : Nat) :=
  t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 d ∧
    Method.reserve8.args t used add

def vacant (m : Memory) (d : Nat) :=
  ((m.writeLE d 8 0).writeLE (d+8) 8 1).writeLE (d+16) 8 0

theorem init (m : Memory) (d off : Nat) :
    MemFrame m (vacant m d) [(d,d+24)] ∧ Vec (vacant m d) d 1 0 off [] := by
  constructor
  · unfold vacant
    iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  refine ⟨?_,?_,?_,rfl,by decide,by decide,by omega⟩ <;>
    simp (disch := omega) only [vacant,readLE_writeLE_self,readLE_writeLE_disjoint] <;> rfl

def touched (sp d off : Nat) := [(sp-120,sp),(d,d+16),(Arena.base+off,cursor+8)]

theorem reserve (e : Space sp h s.mem) (p : Pool s.mem off)
    (v : Vec s.mem d ptr cap off xs) (g : request t sp d used add)
    (pc : t.rip=0x208a00#64) (mt : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (hr : ret<2^47) (lb : sp≤d) (ub : d+24≤sp+h)
    (sizeEq : Method.reserve8.alloc cap (used+add)=newCap)
    (room : off+newCap≤limit) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧ MemFrame s.mem u.mem (touched sp d off) ∧
      Pool u.mem (off+newCap) ∧ Vec u.mem d (Arena.base+off) newCap (off+newCap) xs := by
  have lo := e.low
  have hi := e.high
  have so := v.fits
  have prior : xs.length=0 ∨ ptr+xs.length≤Arena.base+off := by
    by_cases h : 0<cap
    · have := v.prior h;omega
    · omega
  have bot : 0x227db0≤bssEnd := by decide
  obtain ⟨_,ce,_,le⟩ := Buffer.floor
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have co := p.free
  have vt : Vec t.mem d ptr cap off xs := by
    rcases prior with h|h
    · refine ⟨(f.readLE _ _ (by simp;omega)).trans v.head,
        (f.readLE _ _ (by simp;omega)).trans v.pointer,(f.readLE _ _ (by simp;omega)).trans v.len,
        ?_,so,v.addr,v.prior⟩
      rw [List.eq_nil_of_length_eq_zero h];rfl
    · exact v.frame f (by simp;omega) (by simp;omega)
  have r := Arena.grow t .reserve8 sp d ptr cap used add off ret xs (Or.inr rfl) pc g.1 g.2.1 g.2.2
    (p.pass f (by simp;omega) (by simp;omega)) vt (by omega) lb (by omega)
    ((f.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((f.accessible _ _ _).trans (e.wr (by omega) (by omega))) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) (by rw [sizeEq];exact room)
  dsimp only at r
  rw [sizeEq] at r
  have sz : cap≤newCap := by unfold Method.alloc at sizeEq;omega
  refine r.mono ?_
  rintro u ⟨u4,gu,pu,fu,vu⟩
  exact ⟨u4,gu,f.trans fu (by simp [updated,touched];intros;omega),pu,vu⟩


end Sha.Scratch
end HarnessX86.Process
