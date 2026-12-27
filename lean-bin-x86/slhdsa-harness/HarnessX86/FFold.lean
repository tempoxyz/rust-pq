import HarnessX86.FState
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def LoadFold (f : F) : Prop :=
  ∀ (s : State) (sp pos : Nat), s.rip = BitVec.ofNat 64 f.preFold → s.regs 4 = BitVec.ofNat 64 sp →
    sp+f.acc+208 ≤ 2^47 → s.mem.accessible (sp+f.acc+200) 8 false →
    s.mem.readLE (sp+f.acc+200) 8 = pos →
    ReachesRet image (BitVec.ofNat 64 f.fold.head) s fun t =>
      (∀ w ∈ [3,4,5,12,13],t.regs w = s.regs w) ∧
      t.regs 14 = 0 ∧ t.regs 15 = BitVec.ofNat 64 (sp+f.acc) ∧
      t.regs 0 = BitVec.ofNat 64 pos ∧ t.mem = s.mem

def Turn (f : F) : Prop :=
  ∀ (s : State) (sp i k : Nat), s.rip = BitVec.ofNat 64 f.fold.done → s.regs 4 = BitVec.ofNat 64 sp →
    i < k → k ≤ 35 → sp+f.acc ≤ 2^47 → s.mem.accessible sp f.acc true →
    s.mem.readLE (sp+f.idx) 8 = i → s.mem.readLE (sp+f.num) 8 = k →
    ReachesRet image (BitVec.ofNat 64 (if i+1=k then f.finish else f.head)) s fun t =>
      saved s t ∧ t.regs 4 = s.regs 4 ∧ t.regs 2 = BitVec.ofNat 64 (i+1) ∧ t.mem = s.mem

macro "f_load " v:term " at " hd:num : tactic => `(tactic| (
  intro s sp pos pc h4 top hw hm
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at top hw hm ⊢
  janus64_run until [$hd]
  refine ⟨?_,by bv_omega⟩
  intro w hw
  simp at hw
  simp [setRegF,show w≠0 by omega,show w≠14 by omega,show w≠15 by omega]))

macro "f_turn " v:term " to " hd:num fin:num : tactic => `(tactic| (
  intro s sp i k pc h4 hi hk top hw idx cnt
  simp only [$v:term] at top hw idx cnt ⊢
  janus64_run until [$hd,$fin]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    simp [saved,setRegF]))

abbrev F.roots (f : F) : ByteLoop := ⟨f.fold.head,f.fold.latch,f.fold.done,14,4,f.x,f.acc,f.n⟩
structure Fold (f : F) : Prop where
  load : LoadFold f
  stream : Stream.Code f.roots 15 f.cross false
  turn : Turn f

theorem loadFold16 : LoadFold f16 := by f_load f16 at 0x21b8bd
theorem turn16 : Turn f16 := by f_turn f16 to 0x21b1b9 0x21b91b
theorem fold16 : Fold f16 := ⟨loadFold16,f16_9_stream,turn16⟩
theorem loadFold24 : LoadFold f24 := by f_load f24 at 0x21f00d
theorem turn24 : Turn f24 := by f_turn f24 to 0x21e759 0x21f06b
theorem fold24 : Fold f24 := ⟨loadFold24,f24_9_stream,turn24⟩
theorem loadFold32 : LoadFold f32 := by f_load f32 at 0x2228ed
theorem turn32 : Turn f32 := by f_turn f32 to 0x222066 0x22294b
theorem fold32 : Fold f32 := ⟨loadFold32,f32_9_stream,turn32⟩

end Forest
end HarnessX86.Process
