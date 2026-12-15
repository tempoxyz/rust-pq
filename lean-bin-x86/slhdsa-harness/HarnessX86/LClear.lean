import HarnessX86.LBefore
import HarnessX86.LStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def clearRegs (r : Shape) (z : Args) (s : State) :=
  early r z s ∧ s.regs (if r.n=16 then 14 else 12)=0#64 ∧
    (r.n=24 → s.regs 13=BitVec.ofNat 64 (z.sp+r.buf))

theorem clearRegs.pass (h : Real r) (c : clearRegs r z s) (g : saved s t) :
    clearRegs r z t := by
  refine ⟨early.pass h c.1 g,?_,fun w => g.r13.trans (c.2.2 w)⟩
  rw [← c.2.1];split
  · exact g.r14
  · exact g.r12

def ToSet (r : Shape) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 r.digit →
    s.regs 4=BitVec.ofNat 64 z.sp → early r z s →
    0x227db0≤z.sp-8 → z.sp+r.frame≤2^47 →
    s.mem.accessible (z.sp-8) 8 true → HasSet s.mem →
    ReachesRet image 0x205a10#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+r.buf) ∧
      t.regs 6=0#64 ∧ t.regs 2=4288#64 ∧
      t.mem=s.mem.writeLE (z.sp-8) 8 r.cleared ∧ clearRegs r z t

local macro "rec_set " u:term " variant " v:term " impl " c:term : tactic => `(tactic| (
  intro s z pc h4 r lo hi hw h
  obtain ⟨aa,av⟩ := h
  simp [Shape.buf,$u:term] at pc hi ⊢
  janus64_run until [0x205a10]
  simp [clearRegs,early,Shape.buf,Shape.n,Keys.Variant.n,$u:term,$v:term,$c:term,setRegF] at r ⊢
  all_goals try simp only [r.1,r.2.1,r.2.2.1,r.2.2.2]
  all_goals first | exact r | bv_omega | (obtain ⟨_,_,_,_⟩ := r;repeat' first | assumption | constructor | bv_omega)))

theorem toSet16 : ToSet l16 := by rec_set l16 variant Keys.q16 impl Portable.b16
theorem toSet24 : ToSet l24 := by rec_set l24 variant Keys.q24 impl Portable.b24
theorem toSet32 : ToSet l32 := by rec_set l32 variant Keys.q32 impl Portable.b32

theorem toSet (h : Real r) : ToSet r := by
  rcases h with rfl|rfl|rfl
  · exact toSet16
  · exact toSet24
  · exact toSet32

end Sha.Recover
end HarnessX86.Process
