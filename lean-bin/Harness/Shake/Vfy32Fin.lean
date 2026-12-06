/-
`slh_verify_internal::<32>` from `fors_pk_from_sig`'s return (`0x22e274`) to its own return: the
hypertree loop, the compare with `PK.root` (`memcmp`), the epilogue.
-/
import Harness.Shake.Vfy32Ret
import Harness.Shake.Ht32Loop
import Harness.Shake.Vfy16Init
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy32

arm64_proof_prelude


/-- What the loop setup leaves alone. -/
abbrev KI32 : List (BitVec 5) := [19#5, 20#5, 21#5, 26#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- `0x22e274`: `d > 0`, so on to the loop at `0x22e2a0` with layer 0, offset 0, the hypertree
signature at `0x123006a + |SIG_FORS|`, `PK.seed` in `x22`, the leaf in `x2`. -/
theorem vinit (s : State) (d fs leaf : Nat) (hd : 0 < d) (hd32 : d < 2 ^ 32) (hl : leaf < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e274#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 leaf)
    (hnext : ∀ s' : State, s'.pc = 0x22e2a0#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 leaf →
      s'.readReg64 (.gpr 22#5) = 0x123000a#64 →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 0 →
      s'.readReg64 (.gpr 25#5) = s.sp + 144#64 →
      s'.readReg64 (.gpr 27#5) = 0x123006a#64 + BitVec.ofNat 64 fs →
      KeepRegsV KI32 s s' →
      SepWP Harness.Text.textProg target s' F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := vfy32_hasCode
  have hz : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d)) == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.truncate_eq_setWidth, BitVec.toNat_ofNat]; omega
  wp_sym_steps 1
  try simp only [hz, Bool.false_eq_true, ite_false]
  wp_sym_steps 10
  rw [Fpk16.w32_of leaf hl, Fpk16.w64_of32 leaf hl]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, BitVec.add_comm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KI32, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

theorem fold_len32 (seed htsig : List (BitVec 8)) (hp X : Nat) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), st.1.length = 32 →
      (js.foldl (Ht32.htStep seed htsig hp X) st).1.length = 32
  | [], _, h => h
  | j :: js, st, _ => by
    rw [List.foldl_cons]
    exact fold_len32 seed htsig hp X js _ (Xpk32.rootP_length _ _ _ _ _ _ _)

set_option maxHeartbeats 64000000 in
/-- `0x22e274` to the return: `d > 0` layers, then `x0 = 1` exactly when the last node is
`PK.root`. -/
theorem vfin (hmc : MemcmpOk) (hx : subroutine_ok Harness.Text.textProg 0x22cfa4#64 Xpk32.xpk32Spec)
    (s : State) (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 w : BitVec 64)
    (seed htsig node : List (BitVec 8)) (hseed : seed.length = 32) (hnode : node.length = 32)
    (root : List (BitVec 8)) (hroot : root.length = 32)
    (d X R hp t l fs off0 off : Nat)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 2144 + 32 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hl : l < 2 ^ 32) (hoff1 : off0 ≤ off) (hoff2 : off + 2600 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e274#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 l)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 R)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 t)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (2 ^ hp - 1))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if ((List.range' 0 d).foldl (Ht32.htStep seed htsig hp X) (node, t, l)).1 = root then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off ≤ off' → off' ≤ off + 2600 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
        ((s.sp + 112#64) ↦ₛ ((List.range' 0 d).foldl (Ht32.htStep seed htsig hp X) (node, t, l)).1) ∗
        memRegion (s.sp + 144#64) 32 ∗ Ht16.Used off0 off' ∗
        Ht32.Inv s.sp 0x123000a#64 (0x123006a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 24#64) ↦ₛ root) ∗ F)) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₆₄ w) ∗ ((s.sp + 112#64) ↦ₛ node) ∗ memRegion (s.sp + 144#64) 32 ∗
        Ht16.Used off0 off ∗ Ht32.Inv s.sp 0x123000a#64 (0x123006a#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 24#64) ↦ₛ root) ∗ F) post := by
  refine vinit s d fs l hd0 hd hl _ _ post hpc hrun hal hx28 hx22 hx24 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 g2 g22 g23 g24 g25 g27 hk1
  rw [pointsTo64_split32 s.sp w, ← hsp1]
  refine sepWP_of_pre_eq ?_ (Ht32.vloop hx s1 0x123000a#64 (0x123006a#64 + BitVec.ofNat 64 fs) seed
    htsig node (w.extractLsb' 0 32) hseed hnode 0 d d X R hp t l off0 off (by omega) (by omega) hd hXd hR64
    hsig hX hp0 hp32 ht hoff1 hoff2
    (((s1.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      Saved (s1.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      ((s1.sp + 24#64) ↦ₛ root) ∗ F)
    r30 post hpc1 hrun1 hal1 (by rw [hk1.1 20#5 (by decide), hx20])
    (by rw [g23]; simp) g24 (by rw [hk1.1 26#5 (by decide), hx26]) g27
    (by rw [hk1.1 19#5 (by decide), hx19]) g2 (by rw [hk1.1 21#5 (by decide), hx21]) g22
    (by rw [g25, hsp1]) (by rw [hk1.1 28#5 (by decide), hx28]) (by rw [hk1.1 29#5 (by decide), hx29]) ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2 off' h1 h2
  have hfin := fold_len32 seed htsig hp X (List.range' 0 d) (node, t, l) hnode
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (vcmp hmc s2 _ root hfin hroot r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    ((s2.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ memRegion (s2.sp + 144#64) 32 ∗ Ht16.Used off0 off' ∗
      Ht32.Inv s2.sp 0x123000a#64 (0x123006a#64 + BitVec.ofNat 64 fs) seed htsig ∗
      ((s2.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      F)
    post hpc2 hrun2 hal2 ?_)
  · ac_rfl
  intro s3 hpc3 hrun3 hsp3 h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv3
  have hs : s2.sp = s.sp := by rw [hsp2, hsp1]
  refine cast (congrArg (post s3) ?_) (hnext s3 hpc3 hrun3 (by rw [hsp3, hs]) h0
    e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 (by rw [hv3, hk2.2.2, hk1.2.2]) off' h1 h2)
  rw [hs]; ac_rfl

end Harness.Shake.Vfy32
