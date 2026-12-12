/- All chains of Algorithm 7. No assumption on the digits or the implemented PRF is left at the caller. -/
import Harness.Shake.Sign24WChain
import Harness.Shake.Sig24Spec
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

theorem wgetD (ds : List Nat) (i : Nat) (h : i < ds.length) : ds.getD i 0 = ds[i] := by
  simp [h]

/-- The WOTS+ signature bytes of chains `i, ..., i + m - 1`. -/
def wsigF (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64) (ds : List Nat) :
    Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | i, m + 1 => wval seed sk L leaf tree i (BitVec.ofNat 32 (ds.getD i 0)) ++
      wsigF seed sk L leaf tree ds (i + 1) m

theorem wsigF_length (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) : ∀ m i, (wsigF seed sk L leaf tree ds i m).length = 24 * m := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; simp only [wsigF, List.length_append, wval_length, ih]; omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem wloop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (L leaf n : Nat) (hL : L < 2 ^ 32) (hn : n < 2 ^ 32) (tree hpv dp : BitVec 64) (ds : List Nat)
    (hdl : n ≤ ds.length)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (m i : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
      (w : BitVec 64),
    VIo off0 cap data.length off ptr →
    off0 + 4 * (data.length + 24 * (m + 1)) ≤ 0x1000000 → i + m + 1 = n →
    s.pc = 0x22d5cc#64 → s.status = .Running → s.spAligned = true → WRegs s L i data.length →
    (∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (w' : BitVec 64),
      VIo off0 cap' (data.length + 24 * (m + 1)) off' ptr' →
      sf.pc = 0x22d800#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      WRegs sf L n (data.length + 24 * (m + 1)) → sf.readReg64 (.gpr 21#5) = hpv →
      KeepRegsV KW s sf →
      SepWP Harness.Text.textProg target sf
        (WInv s.sp seed sk tree dp hpv ds leaf n w' off0 cap' off' ptr'
          (data ++ wsigF seed sk L leaf tree ds i (m+1)) F) post) →
    SepWP Harness.Text.textProg target s
      (WInv s.sp seed sk tree dp hpv ds leaf n w off0 cap off ptr data F) post := by
  intro m
  induction m with
  | zero =>
    intro i s ptr off0 cap off data w hv hfit hi pc run al r hnext
    refine wchainD hdr hmc hs hth s seed sk hseed hsk L leaf i n hL (by omega) hn tree hpv dp w
      ds (by omega) ptr off0 cap off data hv (by omega) F target post pc run al r ?_
    intro s1 cap1 ptr1 off1 hv1 pc1 run1 al1 sp1 r1 h1 k1
    rw [ite_eq_left (by omega : i+1=n)] at pc1
    rw [show i+1=n by omega] at r1
    refine sepWP_of_pre_eq ?_ (hnext s1 cap1 ptr1 off1 (BitVec.ofNat 64 data.length)
      hv1 pc1 run1 al1 sp1 r1 h1 k1)
    simp only [wsigF, wgetD ds i (by omega), List.append_nil]
  | succ m ih =>
    intro i s ptr off0 cap off data w hv hfit hi pc run al r hnext
    refine wchainD hdr hmc hs hth s seed sk hseed hsk L leaf i n hL (by omega) hn tree hpv dp w
      ds (by omega) ptr off0 cap off data hv (by omega) F target post pc run al r ?_
    intro s1 cap1 ptr1 off1 hv1 pc1 run1 al1 sp1 r1 h1 k1
    rw [ite_eq_right (by omega : i+1≠n)] at pc1
    have hlen : (data ++ wval seed sk L leaf tree i (BitVec.ofNat 32 ds[i])).length =
        data.length + 24 := by simp only [List.length_append, wval_length]
    rw [← hlen] at hv1 r1
    rw [← sp1]
    refine ih (i+1) s1 ptr1 off0 cap1 off1 _ _ hv1 (by rw [hlen]; omega)
      (by omega) pc1 run1 al1 r1 ?_
    intro s2 cap2 ptr2 off2 w2 hv2 pc2 run2 al2 sp2 r2 h2 k2
    rw [hlen, show data.length + 24 + 24 * (m + 1) = data.length + 24 * (m + 1 + 1) by omega]
      at hv2 r2
    refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 w2 hv2 pc2 run2 al2
      (sp2.trans sp1) r2 h2 (k1.trans k2))
    rw [sp1]
    simp only [wsigF, wgetD ds i (by omega), List.append_assoc]

theorem wsigF_range (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) : ∀ m i, wsigF seed sk L leaf tree ds i m =
      (List.range' i m).flatMap fun c => wval seed sk L leaf tree c (BitVec.ofNat 32 (ds.getD c 0)) := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; rw [wsigF, ih, List.range'_succ, List.flatMap_cons]

/-- The loop's 51 chains are `wsigB`, when the digits fit in 32 bits. -/
theorem wsigF_eq (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) (hl : 51 ≤ ds.length) (hd : ∀ j (h : j < ds.length), ds[j] < 2 ^ 32) :
    wsigF seed sk L leaf tree ds 0 51 =
      Sig24.wsigB seed sk (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf) ds := by
  rw [wsigF_range, ← List.range_eq_range', Sig24.wsigB, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  have hc' : c < ds.length := by omega
  have h1 : ds.getD c 0 = ds[c]! := by simp [hc']
  have h2 : (BitVec.ofNat 32 ds[c]!).toNat = ds[c]! := by
    have := hd c hc'
    simp only [getElem!_pos ds c hc', BitVec.toNat_ofNat]
    omega
  simp only [wval, whChain, wsecret, h1, h2]


end Harness.Shake.Sign24
