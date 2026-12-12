/- Compose the address prefix, absorb and squeeze with the actual chain loop back edge. -/
import Harness.Shake.Sign24WMove
import Harness.Shake.Sign24WAbsorb
import Harness.Shake.Xmss24Wots
import Harness.Shake.Start24Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

/-- The writable scratch and the immutable inputs for one WOTS+ chain. -/
def WHMem (sp : BitVec 64) (seed : List (BitVec 8)) (tr : BitVec 64) (leaf : Nat)
    (m : List (BitVec 8)) : SepProp :=
  ((sp + 384#64) ↦ₛ m) ∗ ((sp + 96#64) ↦₆₄ tr) ∗ ((sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
  memRegion (sp + 408#64) 28 ∗ ((sp + 240#64) ↦ₛ seed) ∗
  memRegion (sp + 440#64) 208 ∗ memRegion (sp + 648#64) 208 ∗ memRegion (sp + 856#64) 24 ∗
  Tables ∗ rc ∗ stackFrameAt sp 512

/-- Registers stable across the chain loop. -/
def WHRegs (s : State) (L c dg : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = s.sp + 440#64 ∧ s.readReg64 (.gpr 20#5) = s.sp + 384#64 ∧
  s.readReg64 (.gpr 22#5) = s.sp + 856#64 ∧ s.readReg64 (.gpr 29#5) = s.sp + 648#64 ∧
  s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 L ∧ s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c ∧
  s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 dg

theorem WHRegs.keep {s t : State} {L c dg : Nat} (h : WHRegs s L c dg)
    (k : KeepRegsV KMv s t) (hsp : t.sp = s.sp) : WHRegs t L c dg := by
  unfold WHRegs
  rw [hsp, k.1 19#5 (by decide), k.1 20#5 (by decide), k.1 22#5 (by decide),
    k.1 29#5 (by decide), k.1 25#5 (by decide), k.1 28#5 (by decide), k.1 27#5 (by decide)]
  exact h

theorem keepHash {s t : State} (h : KeepRegs KWa s t) :
    KeepRegsV (29#5 :: KWa) s t := by
  refine ⟨fun r hr => ?_, trivial, h.2.2⟩
  rcases List.mem_cons.mp hr with eq | tail
  · subst r; exact h.2.1
  · exact h.1 _ tail

abbrev chainHash (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c j : Nat)
    (m : List (BitVec 8)) := Xmss24.Fh seed (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) m

theorem chainHash_length (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c j : Nat)
    (m : List (BitVec 8)) : (chainHash seed tr L leaf c j m).length = 24 :=
  Spec.shake256_length _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem whash (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 24) (hm : m.length = 24)
    (tr : BitVec 64) (L leaf c j dg : Nat) (hj : j < dg) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d648#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hregs : WHRegs s L c dg) (ht : s.readReg64 (.gpr 21#5) = tr)
    (hjr : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j)
    (hnext : ∀ sf : State, sf.pc = (if j+1 = dg then 0x22d780#64 else 0x22d648#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (j+1) →
      sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KMv s sf →
      SepWP Harness.Text.textProg target sf
        (WHMem s.sp seed tr leaf (chainHash seed tr L leaf c j m) ∗ F) post) :
    SepWP Harness.Text.textProg target s (WHMem s.sp seed tr leaf m ∗ F) post := by
  obtain ⟨h19,h20,h22,hcp,hl,hc,hd⟩ := hregs
  refine sepWP_of_pre_eq ?_ (wstart hs s seed hseed tr L leaf c j
    (((s.sp + 384#64) ↦ₛ m) ∗ ((s.sp + 96#64) ↦₆₄ tr) ∗
     memRegion (s.sp + 648#64) 208 ∗ memRegion (s.sp + 856#64) 24 ∗ F)
    target post hpc hrun hal ht hl hc hjr ?_)
  · unfold WHMem; frame_perm
  intro s1 pc1 run1 al1 sp1 k1
  have ha := result_length seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)
  have hp : (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (wabsorb hmc s1 (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).1 (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2 ha hp m hm
    (((s.sp + 96#64) ↦₆₄ tr) ∗ ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
     memRegion (s.sp + 408#64) 28 ∗ ((s.sp + 240#64) ↦ₛ seed) ∗ Tables ∗ F)
    target post pc1 run1 al1 (by rw [sp1, k1.1 19#5 (by decide), h19])
    (by rw [sp1, k1.1 20#5 (by decide), h20]) (by rw [sp1, k1.1 22#5 (by decide), h22])
    (by rw [sp1, k1.2.1, hcp]) ?_)
  · rw [sp1]; frame_perm
  intro s2 pc2 run2 al2 sp2 k2
  have sp2' := sp2.trans sp1
  have kept := keepHash ((KeepRegs.mono (rs' := KWa) (by decide) k1).trans k2)
  have eq : chainHash seed tr L leaf c j m =
      Sponge.finishRef (Sponge.absorbL (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)) m).1 (Sponge.absorbL (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)) m).2 24 := by
    unfold chainHash Xmss24.Fh
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
  have len := chainHash_length seed tr L leaf c j m
  refine sepWP_of_pre_eq ?_ (wmove s2 _ len tr j dg hj hdg
    (((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ memRegion (s.sp + 408#64) 28 ∗
     ((s.sp + 240#64) ↦ₛ seed) ∗ memRegion (s.sp + 440#64) 208 ∗ memRegion (s.sp + 648#64) 208 ∗
     Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
    target post pc2 run2 al2 (by rw [kept.1 26#5 (by decide), hjr])
    (by rw [kept.1 27#5 (by decide), hd]) ?_)
  · rw [sp2', sp1, eq]; frame_perm
  intro s3 pc3 run3 al3 sp3 hj3 ht3 k3
  refine SepWP.weaken_pre ?_ (hnext s3 pc3 run3 al3 (sp3.trans sp2') hj3 ht3
    ((KeepRegsV.mono (by decide) kept).trans k3))
  rw [sp2']
  unfold WHMem
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 856#64) len)
  exact Entails.of_eq (by first | frame_perm | (simp only [Tables] <;> frame_perm))

abbrev whChain (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c : Nat)
    (j n : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  Xmss24.chainH seed (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) j n m

theorem hashLoop (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 24)
    (tr : BitVec 64) (L leaf c dg : Nat) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (n : Nat) :
    ∀ (s : State) (j : Nat) (m : List (BitVec 8)), m.length = 24 → j + (n+1) = dg →
    s.pc = 0x22d648#64 → s.status = .Running → s.spAligned = true →
    WHRegs s L c dg → s.readReg64 (.gpr 21#5) = tr →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 j →
    (∀ sf : State, sf.pc = 0x22d780#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KMv s sf →
      SepWP Harness.Text.textProg target sf (WHMem s.sp seed tr leaf (whChain seed tr L leaf c j (n+1) m) ∗ F) post) →
    SepWP Harness.Text.textProg target s (WHMem s.sp seed tr leaf m ∗ F) post := by
  induction n with
  | zero =>
    intro s j m hm hj pc run al hregs ht hjr hnext
    refine whash hmc hs s seed m hseed hm tr L leaf c j dg (by omega) hdg F target post pc run al hregs ht hjr ?_
    intro s1 pc1 run1 al1 sp1 _ ht1 k1
    rw [ite_eq_left (by omega : j+1=dg)] at pc1
    simpa only [whChain, Xmss24.chainH, chainHash] using hnext s1 pc1 run1 al1 sp1 ht1 k1
  | succ n ih =>
    intro s j m hm hj pc run al hregs ht hjr hnext
    refine whash hmc hs s seed m hseed hm tr L leaf c j dg (by omega) hdg F target post pc run al hregs ht hjr ?_
    intro s1 pc1 run1 al1 sp1 hj1 ht1 k1
    rw [ite_eq_right (by omega : j+1 ≠ dg)] at pc1
    rw [← sp1]
    refine ih s1 (j+1) _ (chainHash_length _ _ _ _ _ _ _) (by omega) pc1 run1 al1
      (hregs.keep k1 sp1) ht1 hj1 ?_
    intro s2 pc2 run2 al2 sp2 ht2 k2
    rw [sp1]
    simpa only [whChain, Xmss24.chainH, chainHash] using
      hnext s2 pc2 run2 al2 (sp2.trans sp1) ht2 (k1.trans k2)

end Harness.Shake.Sign24
