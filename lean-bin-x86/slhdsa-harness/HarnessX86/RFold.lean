import HarnessX86.RPoint
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Inject (r : R) : Prop :=
  ∀ (s : State) (z : Args) (i pos : Nat),
    s.rip = BitVec.ofNat 64 r.done → Core r z s i → z.sp%16 = 0 →
    z.sp+r.frame ≤ 2^47 → s.mem.accessible z.sp r.frame true →
    s.mem.readLE (z.sp+r.acc+200) 8 = pos →
    ReachesRet image (BitVec.ofNat 64 r.fold.head) s fun t =>
      Core r z t i ∧ t.regs 0 = BitVec.ofNat 64 pos ∧ t.regs r.jr = 0 ∧
      t.regs 5 = BitVec.ofNat 64 (z.sp+r.acc) ∧
      t.mem = copyMem s.mem (z.sp+r.aa) (z.sp+r.x) r.n

def Turn (r : R) : Prop :=
  ∀ (s : State) (z : Args) (i : Nat),
    s.rip = BitVec.ofNat 64 r.fold.done → Core r z s i → i < r.count →
    z.sp+r.frame ≤ 2^47 → s.mem.accessible z.sp r.frame true →
    s.mem.readLE (z.sp+r.dlen) 8 = r.count → s.mem.readLE (z.sp+r.safe) 8 = r.count+z.hp →
    (r.n≠24 → s.mem.readLE (z.sp+r.idx) 8 = i) → (r.n=24 → s.mem.readLE (z.sp+48) 8 = z.sig) →
    ReachesRet image (BitVec.ofNat 64 (if i+1=r.count then r.last else r.head)) s fun t =>
      Core r z t (i+1) ∧ Index r t z.sp z.sig (i+1) (r.count+z.hp) ∧ t.mem = s.mem

macro "r_inject " v:term " to " hd:num " via " st:ident " at " src:num " or " dst:num : tactic => `(tactic| (
  rintro s z i pos pc ⟨h4,ar,br,sr,er⟩ al hi hw hpos
  have align : ∀ k : Nat, (z.sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp only [$v:term,R.frame,Nat.add_assoc,Nat.reduceAdd] at ar br sr er hi hw hpos ⊢
  janus64_run [al,align] until [$hd]
  refine ⟨?_,by bv_omega,$st s.mem (z.sp+$src) (z.sp+$dst)⟩
  constructor <;> simp only [setRegF] <;> first | assumption | exact h4 | exact ar | exact br | exact sr | exact er))

macro "r_turn " v:term " to " hd:num " or " fin:num : tactic => `(tactic| (
  rintro s z i pc ⟨h4,ar,br,sr,er⟩ il hi hw hl hb ix sg
  simp [$v:term,R.frame,R.count] at ar br sr er il hi hw hl hb ix sg ⊢
  janus64_run until [$hd,$fin]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | omega
    refine ⟨?_,?_,rfl⟩
    · constructor <;> simp [setRegF,h4,ar,br,sr,er] <;> first | assumption | bv_omega
    · simp [Index,setRegF,hb,er,sg]))

theorem inject16 : Inject v16 := by r_inject v16 to 0x21bf7d via store16 at 0 or 96
theorem turn16 : Turn v16 := by r_turn v16 to 0x21bc43 or 0x21bfd7

theorem inject24 : Inject v24 := by r_inject v24 to 0x21f7bd via store24 at 80 or 144
theorem turn24 : Turn v24 := by r_turn v24 to 0x21f3d3 or 0x21f81b

theorem inject32 : Inject v32 := by r_inject v32 to 0x22306d via store32 at 336 or 128
theorem turn32 : Turn v32 := by r_turn v32 to 0x222c78 or 0x2230cb

end Recovery
end HarnessX86.Process
