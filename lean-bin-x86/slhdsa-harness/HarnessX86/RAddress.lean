import HarnessX86.RBook
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def buildM (r : R) (z : Args) (m : Memory) :=
  let a := z.sp+r.aa
  let m := ((m.writeLE (a+8) 4 z.layer).writeLE a 8 z.tree).writeLE (a+12) 4 1
  let m := (m.writeLE (z.sp+r.kp) 4 z.kp).writeLE (a+16) 4 z.kp
  (m.writeLE (a+20) 8 0).writeLE (z.sp-8) 8 r.seeded

def ToSeed (r : R) : Prop :=
  ∀ (s : State) (z : Args), s.rip = BitVec.ofNat 64 r.digit → s.regs 4 = BitVec.ofNat 64 z.sp →
    Early r z s → 8 ≤ z.sp → z.sp+r.frame ≤ 2^47 → s.mem.accessible (z.sp-8) (8+r.frame) true →
    z.kp < 2^32 → z.layer < 2^32 → z.tree < 2^64 →
    ReachesRet image (BitVec.ofNat 64 r.tree.seed) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+r.acc) ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+r.aa) ∧
      saved s t ∧ t.mem = buildM r z s.mem

macro "r_seed " v:term " to " pc:num : tactic => `(tactic| (
  rintro s z hp h4 ⟨h3,ht,hk,_,h5⟩ lo hi hw kp ly tr
  simp [$v:term,R.frame] at h3 ht hk h5 hi hw ⊢
  janus64_run until [$pc]
  refine ⟨by bv_omega,by bv_omega,by bv_omega,by simp [saved,setRegF],?_⟩
  rw [show z.layer%4294967296=z.layer by omega,show z.kp%4294967296=z.kp by omega]
  rfl))

theorem seed16 : ToSeed v16 := by r_seed v16 to 0x21c200
theorem seed24 : ToSeed v24 := by r_seed v24 to 0x21fa20
theorem seed32 : ToSeed v32 := by r_seed v32 to 0x2232d0

def seedArea (r : R) (sp off : Nat) := (sp+r.kp,sp+r.kp+4) :: safeArea r sp off

theorem buildOK (l : Layout r) (k : Slots r) (e : Space r z m)
    (hm : m1 = buildM r z m) :
    MemFrame m m1 [(z.sp-8,z.sp),(z.sp+r.aa,z.sp+r.aa+28),(z.sp+r.kp,z.sp+r.kp+4)] ∧
    m1.readLE (z.sp-8) 8 = r.seeded ∧ m1.readLE (z.sp+r.kp) 4 = z.kp ∧
    adrs m1 (z.sp+r.aa) = Spec.wotsPkAdrs z.address := by
  have lo := e.lo
  have hi := l.seeded
  have low := k.low
  have hl := e.layer
  have hk := e.kp
  have ht := e.tree
  refine ⟨?_,?_,?_,?_⟩
  · rw [hm];unfold buildM
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  case refine_4 =>
    unfold adrs Spec.wotsPkAdrs Args.address Spec.Adrs.setTypeAndClear Spec.WOTS_PK
    congr 1 <;> rw [hm] <;> simp only [buildM]
    all_goals
      repeat' first | rw [readLE_writeLE_self] |
        rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)] |
        rw [readLE_writeLE_disjoint _ _ (by omega)]
      try rw [Nat.mod_eq_of_lt (by omega)]
      try simp
  all_goals
    rw [hm];simp only [buildM]
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]

end Recovery
end HarnessX86.Process
