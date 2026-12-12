/-
`slh_sign_internal::<32>` from its entry (`0x22f670`) to the return of `h_msg` (`0x22f97c`): the
prologue, `PRF_msg` (`R = SHAKE256(SK.prf ‖ addrnd ‖ M, 32)` at `sp + 192`) and
`h_msg(R, PK.seed, PK.root, M, m)` into a fresh `Vec<u8>` at `sp + 224` (the digest in the bump arena).
-/
import Harness.Shake.Sign32Pro
import Harness.Shake.Sign32Prf
import Harness.Shake.HMsg32Ok
import Harness.Shake.Wots32Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16
open Harness.Shake.Kg16 (lo4)

namespace Harness.Shake.Sign32

arm64_proof_prelude

/-- The call to `h_msg::<32>` (its callee frame is the 720 bytes below `sp`). -/
theorem call_hmsg (h : subroutine_ok Harness.Text.textProg 0x23051c#64 HMsg32.hMsg32Spec)
    (s : State) (sp vec pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (m off : Nat)
    (hr : r.length = 32) (hseed : seed.length = 32) (hroot : root.length = 32)
    (hmsg : msg.length < 2 ^ 64) (hm : 0 < m) (hoff : off + m ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hsp : s.sp = sp)
    (hpc : s.pc = 0x23051c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vec)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 m) (hx2 : s.readReg64 (.gpr 2#5) = pr)
    (hx3 : s.readReg64 (.gpr 3#5) = ps) (hx4 : s.readReg64 (.gpr 4#5) = pk)
    (hx5 : s.readReg64 (.gpr 5#5) = pm) (hx6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vec ↦₆₄ BitVec.ofNat 64 m) ∗ ((vec + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
         ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ
           Sponge.finishRef (HMsg32.result r seed root msg).1 (HMsg32.result r seed root msg).2 m) ∗
         HMsg32.HeapAt (off + m) ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
         rc ∗ stackFrameAt sp 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion vec 24 ∗ (pr ↦ₛ r) ∗ (ps ↦ₛ seed) ∗ (pk ↦ₛ root) ∗ (pm ↦ₛ msg) ∗
       HMsg32.HeapAt off ∗ rc ∗ stackFrameAt sp 720 ∗ F) post := by
  subst hsp
  refine SepWP.call_subroutine_frame h (x := (vec, m, pr, ps, pk, pm, r, seed, root, msg, off))
    (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm'
    simp only [HMsg32.hMsg32Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx6, hr, hseed, hroot, hmsg, hm, hoff⟩,
      by simpa only [sepConj_assoc] using hm'⟩
  · intro R' sf _ h
    simp only [HMsg32.hMsg32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [HMsg32.hMsg32Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [HMsg32.hMsg32Spec, sepConj_assoc]

/-- `SK.prf` as the prologue copies it: the second 32 bytes of the key global. -/
abbrev prfOf (h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : BitVec 16) : List (BitVec 8) :=
  unpack64 (lo4 h16 h17 h18 h19) ++ unpack64 (lo4 h20 h21 h22 h23) ++ unpack64 (lo4 h24 h25 h26 h27) ++ unpack64 (lo4 h28 h29 h30 h31)

theorem prfOf_length (h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : BitVec 16) :
    (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31).length = 32 := by
  simp [prfOf, unpack64]

set_option maxHeartbeats 32000000 in
/-- `0x22f670` to the return of `h_msg` (`0x22f97c`), with `S = sp - 1056` the new frame. -/
theorem shead (hms : MemsetOk) (hmc : MemcpyOk)
    (hHM : subroutine_ok Harness.Text.textProg 0x23051c#64 HMsg32.hMsg32Spec)
    (s : State) (S : BitVec 64) (hS : S = s.sp - 1056#64)
    (h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 : BitVec 16)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 v0 v1 v2 v3 v4 v5 v6 v7 p pm :
      BitVec 64)
    (rnd seed root msg : List (BitVec 8)) (m off : Nat)
    (hrnd : rnd.length = 32) (hseed : seed.length = 32) (hroot : root.length = 32)
    (hmsg : msg.length < 2 ^ 64) (hm : 0 < m) (hoff : off + m ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f670#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx1 : s.readReg64 (.gpr 1#5) = p) (hx2 : s.readReg64 (.gpr 2#5) = pm)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length)
    (hnext : ∀ sf : State, sf.pc = 0x22f97c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = S → sf.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length →
      sf.readReg64 (.gpr 22#5) = pm → sf.readReg64 (.gpr 23#5) = 0x1244682#64 →
      sf.readReg64 (.gpr 24#5) = s.readReg64 (.gpr 0#5) → sf.readReg64 (.gpr 28#5) = p →
      calleeSavedVRegs sf = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target sf
        (Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5))
          (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5))
          (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5))
          (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5))
          (s.readReg64 (.gpr 30#5)) ∗
         ((S + 128#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((S + 136#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗ ((S + 144#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗ ((S + 152#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
         ((S + 160#64) ↦ₛ prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31) ∗ SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗
         memRegion (S + 512#64) 208 ∗ memRegion (S + 720#64) 208 ∗
         ((S + 192#64) ↦ₛ Spec.shake256 (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ++ rnd ++ msg) 32) ∗
         ((S + 224#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((S + 224#64 + 8#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off)) ∗
         ((S + 224#64 + 16#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 off) ↦ₛ
           Sponge.finishRef (HMsg32.result (Spec.shake256 (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ++ rnd ++ msg) 32) seed root msg).1
             (HMsg32.result (Spec.shake256 (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ++ rnd ++ msg) 32) seed root msg).2 m) ∗
         HMsg32.HeapAt (off + m) ∗ memRegion (S + 928#64) 32 ∗ ((p + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
         (0x12446c2#64 ↦ₛ rnd) ∗ (0x1244682#64 ↦ₛ seed) ∗ (0x12446a2#64 ↦ₛ root) ∗
         (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt S 720 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp - 96#64) ↦₆₄ w0) ∗ ((s.sp - 88#64) ↦₆₄ w1) ∗ ((s.sp - 80#64) ↦₆₄ w2) ∗
       ((s.sp - 72#64) ↦₆₄ w3) ∗ ((s.sp - 64#64) ↦₆₄ w4) ∗ ((s.sp - 56#64) ↦₆₄ w5) ∗
       ((s.sp - 48#64) ↦₆₄ w6) ∗ ((s.sp - 40#64) ↦₆₄ w7) ∗ ((s.sp - 32#64) ↦₆₄ w8) ∗
       ((s.sp - 24#64) ↦₆₄ w9) ∗ ((s.sp - 16#64) ↦₆₄ w10) ∗ ((s.sp - 8#64) ↦₆₄ w11) ∗
       ((s.sp - 928#64) ↦₆₄ v0) ∗
       ((s.sp - 920#64) ↦₆₄ v1) ∗
       ((s.sp - 912#64) ↦₆₄ v2) ∗
       ((s.sp - 904#64) ↦₆₄ v3) ∗
       ((s.sp - 896#64) ↦₆₄ v4) ∗
       ((s.sp - 888#64) ↦₆₄ v5) ∗
       ((s.sp - 880#64) ↦₆₄ v6) ∗
       ((s.sp - 872#64) ↦₆₄ v7) ∗ SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗
       (memRegion (S + 512#64) 208 ∗ memRegion (S + 720#64) 208 ∗
        memRegion (S + 192#64) 32 ∗ memRegion (S + 224#64) 24 ∗
        memRegion (S + 928#64) 32 ∗ ((p + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗
        (0x12446c2#64 ↦ₛ rnd) ∗ (0x1244682#64 ↦ₛ seed) ∗ (0x12446a2#64 ↦ₛ root) ∗
        (pm ↦ₛ msg) ∗ HMsg32.HeapAt off ∗ rc ∗ stackFrameAt S 720 ∗ F)) post := by
  have hcode := sign32_hasCode
  refine spro s h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 v0 v1 v2 v3 v4 v5 v6 v7 _ target post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 hx01 hx11 hx21 hx191 hx201 hx221 hx241 hx281 hk1
  rw [← hS] at hsp1
  have cell0 : s.sp - 928#64 = S + 128#64 := by rw [hS]; bv_omega
  have cell1 : s.sp - 920#64 = S + 136#64 := by rw [hS]; bv_omega
  have cell2 : s.sp - 912#64 = S + 144#64 := by rw [hS]; bv_omega
  have cell3 : s.sp - 904#64 = S + 152#64 := by rw [hS]; bv_omega
  have cell4 : s.sp - 896#64 = S + 160#64 := by rw [hS]; bv_omega
  have cell5 : s.sp - 888#64 = S + 160#64 + 8#64 := by rw [hS]; bv_omega
  have cell6 : s.sp - 880#64 = S + 160#64 + 16#64 := by rw [hS]; bv_omega
  have cell7 : s.sp - 872#64 = S + 160#64 + 24#64 := by rw [hS]; bv_omega
  have e448 : s.sp - 544#64 = S + 512#64 := by rw [hS]; bv_omega
  rw [cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7]
  rw [e448] at hx01 hx191
  have hprf := prfOf_length h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31
  -- memset(sp + 512, 0, 208)
  refine sepWP_of_pre_eq (P' := memRegion (S + 512#64) 208 ∗
      (memRegion (S + 720#64) 208 ∗ ((S + 160#64) ↦ₛ prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31) ∗ (0x12446c2#64 ↦ₛ rnd) ∗
       (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt S 176 ∗ memRegion (S + 928#64) 32 ∗
       ((p + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ memRegion (S + 192#64) 32 ∗
       (Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5))
          (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5))
          (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5))
          (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5))
          (s.readReg64 (.gpr 30#5)) ∗ ((S + 128#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((S + 136#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗ ((S + 144#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗ ((S + 152#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
      SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗ memRegion (S + 224#64) 24 ∗ (0x1244682#64 ↦ₛ seed) ∗ (0x12446a2#64 ↦ₛ root) ∗
      HMsg32.HeapAt off ∗ stackFrameAt (S - BitVec.ofNat 64 176) 544 ∗ F))) ?_
    (call_memset hms s1 (S + 512#64) 0#8 208 (by decide) _ 0x22f7c0#64
      target post hpc1 hrun1 hal1 hlr1 hx01 hx11 (by rw [hx21]) ?_)
  · rw [show stackFrameAt S 720 = stackFrameAt S 176 ∗ stackFrameAt (S - BitVec.ofNat 64 176) 544 from stackFrameAt_split S 176 544, prfOf, Wots32.words4]
    ac_rfl
  intro sf hpcf hrunf half hspf hcsf _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  rw [hsp1] at hspf
  rw [← hspf]
  refine sprf hmc sf (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31) rnd msg hprf hrnd
    hmsg pm p (BitVec.ofNat 64 m) _ target post hpcf hrunf half
    (by rw [c19, hx191, hspf]) (by rw [c20, hx201, hx3]) (by rw [c22, hx221, hx2])
    (by rw [c28, hx281, hx1]) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hx02 hx12 hx22' hx32 hx42 hx52 hx62 hx232 hk2
  wp_sym_step
  refine sepWP_of_pre_eq (P' := memRegion (sf.sp + 224#64) 24 ∗ ((sf.sp + 192#64) ↦ₛ Spec.shake256 (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ++ rnd ++ msg) 32) ∗
      (0x1244682#64 ↦ₛ seed) ∗ (0x12446a2#64 ↦ₛ root) ∗ (pm ↦ₛ msg) ∗ HMsg32.HeapAt off ∗ rc ∗
      stackFrameAt sf.sp 720 ∗ (Xmss16.Saved s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5))
          (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5))
          (s.readReg64 (.gpr 24#5)) (s.readReg64 (.gpr 25#5)) (s.readReg64 (.gpr 26#5))
          (s.readReg64 (.gpr 27#5)) (s.readReg64 (.gpr 28#5)) (s.readReg64 (.gpr 29#5))
          (s.readReg64 (.gpr 30#5)) ∗ ((sf.sp + 128#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((sf.sp + 136#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗ ((sf.sp + 144#64) ↦₆₄ lo4 h8 h9 h10 h11) ∗ ((sf.sp + 152#64) ↦₆₄ lo4 h12 h13 h14 h15) ∗
      SK64 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ∗ memRegion (sf.sp + 512#64) 208 ∗ memRegion (sf.sp + 720#64) 208 ∗
      ((sf.sp + 160#64) ↦ₛ prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31) ∗ (0x12446c2#64 ↦ₛ rnd) ∗ memRegion (sf.sp + 928#64) 32 ∗
      ((p + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 m) ∗ F)) ?_
    (call_hmsg hHM _ sf.sp (sf.sp + 224#64) (sf.sp + 192#64) 0x1244682#64
    0x12446a2#64 pm (Spec.shake256 (prfOf h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 ++ rnd ++ msg) 32) seed root msg m off (Spec.shake256_length _ _) hseed hroot hmsg hm hoff
    _ 0x22f97c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show stackFrameAt sf.sp 720 = stackFrameAt sf.sp 176 ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 544 from stackFrameAt_split sf.sp 176 544]
    ac_rfl
  · simp [wp_norm, hsp2]
  · simp [wp_norm]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm]
  · simp [wp_norm, hx02, hsp2]
  · simp [wp_norm, hx12]
  · simp [wp_norm, hx22', hsp2]
  · simp [wp_norm, hx32]
  · simp [wp_norm, hx42]
  · simp [wp_norm, hx52]
  · simp [wp_norm, hx62]
  intro s3 hpc3 hrun3 hal3 hsp3 hcs3
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs3
  simp only [wp_norm] at d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s3 hpc3 hrun3 hal3 (by rw [hsp3, hspf])
    (by rw [d20, hk2.1 20#5 (by decide), c20, hx201, hx3])
    (by rw [d22, hk2.1 22#5 (by decide), c22, hx221, hx2]) (by rw [d23, hx232])
    (by rw [d24, hk2.1 24#5 (by decide), c24, hx241])
    (by rw [d28, hk2.1 28#5 (by decide), c28, hx281, hx1])
    (by rw [dv, hk2.2.2, cv, hk1.2.2]))
  · rw [hspf]; ac_rfl

end Harness.Shake.Sign32
