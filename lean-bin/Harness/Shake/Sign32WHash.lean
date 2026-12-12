/- Compose the address prefix, absorb and squeeze with the actual chain loop back edge. -/
import Harness.Shake.Sign32WMove
import Harness.Shake.Sign32WAbsorb
import Harness.Shake.Wots32Wots
import Harness.Shake.Start32Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start32

namespace Harness.Shake.Sign32

arm64_proof_prelude

/-- The writable scratch and the immutable inputs for one WOTS+ chain. -/
def WHMem (sp : BitVec 64) (seed : List (BitVec 8)) (tr : BitVec 64) (leaf : Nat)
    (m : List (BitVec 8)) : SepProp :=
  ((sp + 448#64) ↦ₛ m) ∗ ((sp + 112#64) ↦₆₄ tr) ∗ ((sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
  memRegion (sp + 480#64) 28 ∗ ((sp + 280#64) ↦ₛ seed) ∗
  memRegion (sp + 512#64) 208 ∗ memRegion (sp + 720#64) 208 ∗ memRegion (sp + 928#64) 32 ∗
  Tables ∗ rc ∗ stackFrameAt sp 512

/-- Registers stable across the chain loop. -/
def WHRegs (s : State) (L c dg : Nat) : Prop :=
  s.readReg64 (.gpr 19#5) = s.sp + 512#64 ∧ s.readReg64 (.gpr 20#5) = s.sp + 448#64 ∧
  s.readReg64 (.gpr 22#5) = s.sp + 928#64 ∧ s.readReg64 (.gpr 25#5) = s.sp + 720#64 ∧
  s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 L ∧ s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 c ∧
  s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 dg

theorem WHRegs.keep {s t : State} {L c dg : Nat} (h : WHRegs s L c dg)
    (k : KeepRegsV KMv s t) (hsp : t.sp = s.sp) : WHRegs t L c dg := by
  unfold WHRegs
  rw [hsp, k.1 19#5 (by decide), k.1 20#5 (by decide), k.1 22#5 (by decide),
    k.1 25#5 (by decide), k.1 26#5 (by decide), k.1 29#5 (by decide), k.1 28#5 (by decide)]
  exact h

theorem keepHash {s t : State} (h : KeepRegs KWa s t) :
    KeepRegsV (29#5 :: KWa) s t := by
  refine ⟨fun r hr => ?_, trivial, h.2.2⟩
  rcases List.mem_cons.mp hr with eq | tail
  · subst r; exact h.2.1
  · exact h.1 _ tail

abbrev chainHash (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c j : Nat)
    (m : List (BitVec 8)) := Wots32.Fh seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j) m

theorem chainHash_length (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c j : Nat)
    (m : List (BitVec 8)) : (chainHash seed tr L leaf c j m).length = 32 :=
  Spec.shake256_length _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem whash (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (s : State) (seed m : List (BitVec 8)) (hseed : seed.length = 32) (hm : m.length = 32)
    (tr : BitVec 64) (L leaf c j dg : Nat) (hj : j < dg) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ff38#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hregs : WHRegs s L c dg) (ht : s.readReg64 (.gpr 21#5) = tr)
    (hjr : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j)
    (hnext : ∀ sf : State, sf.pc = (if j+1 = dg then 0x23006c#64 else 0x22ff38#64) →
      sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j+1) →
      sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KMv s sf →
      SepWP Harness.Text.textProg target sf
        (WHMem s.sp seed tr leaf (chainHash seed tr L leaf c j m) ∗ F) post) :
    SepWP Harness.Text.textProg target s (WHMem s.sp seed tr leaf m ∗ F) post := by
  obtain ⟨h19,h20,h22,hcp,hl,hc,hd⟩ := hregs
  refine sepWP_of_pre_eq ?_ (wstart hs s seed hseed tr L leaf c j
    (((s.sp + 448#64) ↦ₛ m) ∗ ((s.sp + 112#64) ↦₆₄ tr) ∗
     memRegion (s.sp + 720#64) 208 ∗ memRegion (s.sp + 928#64) 32 ∗ F)
    target post hpc hrun hal ht hl hc hjr ?_)
  · unfold WHMem; frame_perm
  intro s1 pc1 run1 al1 sp1 k1
  have ha := result_length seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)
  have hp : (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  refine sepWP_of_pre_eq ?_ (wabsorb hmc s1 (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).1 (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)).2 ha hp m hm
    (((s.sp + 112#64) ↦₆₄ tr) ∗ ((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗
     memRegion (s.sp + 480#64) 28 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ Tables ∗ F)
    target post pc1 run1 al1 (by rw [sp1, k1.1 19#5 (by decide), h19])
    (by rw [sp1, k1.1 20#5 (by decide), h20]) (by rw [sp1, k1.1 22#5 (by decide), h22])
    (by rw [sp1, k1.1 25#5 (by decide), hcp]) ?_)
  · rw [sp1]; frame_perm
  intro s2 pc2 run2 al2 sp2 k2
  have sp2' := sp2.trans sp1
  have kept := keepHash ((KeepRegs.mono (rs' := KWa) (by decide) k1).trans k2)
  have eq : chainHash seed tr L leaf c j m =
      Sponge.finishRef (Sponge.absorbL (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)) m).1 (Sponge.absorbL (result seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) (BitVec.ofNat 32 j)) m).2 32 := by
    unfold chainHash Wots32.Fh
    rw [Sponge.shake256_eq, Sponge.absorbL_append]
  have len := chainHash_length seed tr L leaf c j m
  refine sepWP_of_pre_eq ?_ (wmove s2 _ len tr j dg hj hdg
    (((s.sp + 120#64) ↦₆₄ BitVec.ofNat 64 leaf) ∗ memRegion (s.sp + 480#64) 28 ∗
     ((s.sp + 280#64) ↦ₛ seed) ∗ memRegion (s.sp + 512#64) 208 ∗ memRegion (s.sp + 720#64) 208 ∗
     Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
    target post pc2 run2 al2 (by rw [kept.1 27#5 (by decide), hjr])
    (by rw [kept.1 28#5 (by decide), hd]) ?_)
  · rw [sp2', sp1, eq]; frame_perm
  intro s3 pc3 run3 al3 sp3 hj3 ht3 k3
  refine SepWP.weaken_pre ?_ (hnext s3 pc3 run3 al3 (sp3.trans sp2') hj3 ht3
    ((KeepRegsV.mono (by decide) kept).trans k3))
  rw [sp2']
  unfold WHMem
  sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length (a := s.sp + 928#64) len)
  exact Entails.of_eq (by first | frame_perm | (simp only [Tables] <;> frame_perm))

abbrev whChain (seed : List (BitVec 8)) (tr : BitVec 64) (L leaf c : Nat)
    (j n : Nat) (m : List (BitVec 8)) : List (BitVec 8) :=
  Wots32.chainH seed (BitVec.ofNat 32 L) tr 0#32 (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) j n m

theorem hashLoop (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x2311f4#64 start32Spec)
    (seed : List (BitVec 8)) (hseed : seed.length = 32)
    (tr : BitVec 64) (L leaf c dg : Nat) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (n : Nat) :
    ∀ (s : State) (j : Nat) (m : List (BitVec 8)), m.length = 32 → j + (n+1) = dg →
    s.pc = 0x22ff38#64 → s.status = .Running → s.spAligned = true →
    WHRegs s L c dg → s.readReg64 (.gpr 21#5) = tr →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 j →
    (∀ sf : State, sf.pc = 0x23006c#64 → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → sf.readReg64 (.gpr 21#5) = tr → KeepRegsV KMv s sf →
      SepWP Harness.Text.textProg target sf (WHMem s.sp seed tr leaf (whChain seed tr L leaf c j (n+1) m) ∗ F) post) →
    SepWP Harness.Text.textProg target s (WHMem s.sp seed tr leaf m ∗ F) post := by
  induction n with
  | zero =>
    intro s j m hm hj pc run al hregs ht hjr hnext
    refine whash hmc hs s seed m hseed hm tr L leaf c j dg (by omega) hdg F target post pc run al hregs ht hjr ?_
    intro s1 pc1 run1 al1 sp1 _ ht1 k1
    rw [ite_eq_left (by omega : j+1=dg)] at pc1
    simpa only [whChain, Wots32.chainH, chainHash] using hnext s1 pc1 run1 al1 sp1 ht1 k1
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
    simpa only [whChain, Wots32.chainH, chainHash] using
      hnext s2 pc2 run2 al2 (sp2.trans sp1) ht2 (k1.trans k2)

end Harness.Shake.Sign32
