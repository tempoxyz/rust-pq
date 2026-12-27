import HarnessX86.RInputs
import HarnessX86.WordBytes
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

def Return (r : R) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 r.ret → t.regs 4 = BitVec.ofNat 64 sp →
    sp+r.frame ≤ 2^47 → ret < 2^47 → t.mem.accessible (sp+r.acc+208) 56 true →
    slots s t.mem (sp+r.acc+208) pushes → t.mem.readLE (sp+r.frame-8) 8 = ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+r.frame) ∧ saved s u ∧ u.mem = t.mem

macro "r_ret " v:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [R.frame,$v:term,Nat.add_assoc] at g3 g12 g13 g14 g15 g5 ra hw hs ⊢
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem ret16 : Return v16 := by r_ret v16
theorem ret24 : Return v24 := by r_ret v24
theorem ret32 : Return v32 := by r_ret v32

theorem moveNext (m : Memory) (d a n k : Nat) (h : d+n+k ≤ a ∨ a+n+k ≤ d) :
    (copyMem m d a n).writeLE (d+n) k (m.readLE (a+n) k) = copyMem m d a (n+k) := by
  rw [← (copy_frame m d a n).readLE (a+n) k (by simp;omega),move_one,copyMore _ _ _ _ _ h]

def Publish (r : R) : Prop :=
  ∀ (s : State) (sp d : Nat), s.rip = BitVec.ofNat 64 r.finish → s.regs 4 = BitVec.ofNat 64 sp →
    sp%16 = 0 → sp+r.frame ≤ d → d+r.n ≤ 2^47 → s.mem.accessible sp r.frame true →
    s.mem.accessible d r.n true → s.mem.readLE (sp+r.d) 8 = d →
    ReachesRet image (BitVec.ofNat 64 r.ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = copyMem s.mem d (sp+r.tmp) r.n

macro "r_publish " v:term " to " dst:num : tactic => `(tactic| (
  intro s sp d pc h4 al lo hi hw hd ptr
  simp only [$v:term,R.frame,Nat.reduceAdd] at lo hi hw hd ptr
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$dst]
  first
  | exact store24 s.mem (sp+16) d
  | exact store32 s.mem (sp+16) d
  | rw [show (65536 : Nat) = 256^2 from rfl,writeMod,move_one]
    rw [moveNext s.mem d sp 8 2 (by omega)]
    rw [moveNext s.mem d sp 10 1 (by omega)]
    rw [moveNext s.mem d sp 11 1 (by omega)]
    rw [moveNext s.mem d sp 12 1 (by omega)]
    rw [moveNext s.mem d sp 13 1 (by omega)]
    rw [moveNext s.mem d sp 14 1 (by omega)]
    rw [moveNext s.mem d sp 15 1 (by omega)]))

theorem publish16 : Publish v16 := by r_publish v16 to 0x21c1da
theorem publish24 : Publish v24 := by r_publish v24 to 0x21f9f3
theorem publish32 : Publish v32 := by r_publish v32 to 0x22329c

end Recovery
end HarnessX86.Process
