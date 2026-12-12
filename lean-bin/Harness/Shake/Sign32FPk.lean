import Harness.Shake.Sign32Code
import Harness.Shake.Vfy32Call
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Adrs Harness.Alloc Harness.Sponge.Finish

namespace Harness.Shake.Sign32

arm64_proof_prelude

abbrev KF29 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
/-- `0x22fb04`: `fors_pk_from_sig(sp + 0x138, a, k, sig, md, seed, adrs)` with the address at
`sp + 0xf8` passed on the stack. -/
theorem fpkCall29 (hfpk : subroutine_ok Harness.Text.textProg 0x230a14#64 Fpk32.fpk32Spec)
    (s : State) (md sigp z0 : BitVec 64) (bytes sig seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (a k off : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hheap : off + 20 * k + 20 ≤ 0x1000000) (hL : (a * k + 7) / 8 ≤ bytes.length)
    (hbl : bytes.length < 2 ^ 32) (hka : k * 2 ^ a ≤ 2 ^ 32)
    (hsig : 32 * (k * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hseed : seed.length = 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22fb04#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 sig.length)
    (hx24 : s.readReg64 (.gpr 24#5) = sigp)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hnext : ∀ (sf : State) (off' : Nat), off ≤ off' → off' ≤ 0x1000000 →
      off' ≤ off + 24 * k + 48 →
      sf.pc = 0x22fb34#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 312#64 → KeepRegsV KF29 s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 312#64) ↦ₛ Sponge.finishRef
            (Fpk32.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).1
            (Fpk32.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).2 32) ∗
         (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗
         (s.sp ↦₆₄ (s.sp + 248#64)) ∗ At (s.sp + 248#64) layer tree typ kp w2 w3 ∗ Tables ∗
         rc ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off) ∗
         HeapAt off' ∗ stackFrameAt s.sp 1968 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 312#64) 32 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ (s.sp ↦₆₄ z0) ∗ At (s.sp + 248#64) layer tree typ kp w2 w3 ∗
       Tables ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 1968 ∗ F) post := by
  have hcode := sign32_hasCode
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (Vfy32.call_fpk32 hfpk _ (s.sp + 312#64) md sigp (s.sp + 280#64)
    (s.sp + 248#64) bytes sig seed layer tree typ kp w2 w3 a k off ha0 ha hk0 hk hheap hL hbl hka
    hsig hsl hseed F 0x22fb34#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs off' h1 h2 h3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf off' h1 h2 h3 hpcf hrunf half hspf (by rw [c19])
    ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [wp_norm]
  · simp only [KF29, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      first
      | simp [wp_norm, c20, c21, c22, c23, c24, c25, c26, c27, c28]
      | exact cfp
      | simpa [wp_norm] using cfp
  · simp [wp_norm, cv]

end Harness.Shake.Sign32
