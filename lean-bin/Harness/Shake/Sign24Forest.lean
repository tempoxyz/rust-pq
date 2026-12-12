/- Decode all FORS indices and sign each tree. Preserve the original message digest for recovery. -/
import Harness.Shake.Sign24Recycle
import Harness.Shake.Sign24B2bTop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

theorem authPathF_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) : ∀ j r, j + r = a →
    authPathF seed sk layer tree 3#32 kp i d j r =
      (List.range' j r).flatMap (Sig24.authB seed sk layer tree kp i d a)
  | _, 0, _ => rfl
  | j, r + 1, h => by
    rw [authPathF, List.range'_succ, List.flatMap_cons,
      authPathF_eq seed sk layer tree kp i d a (j + 1) r (by omega)]
    simp only [Sig24.authB]
    rw [show a - j = r + 1 by omega]

theorem forsSigF_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (n : Nat) (ds : List Nat) : ∀ i m,
    forsSigF seed sk layer tree kp 3#32 kp n ds i m =
      (List.range' i m).flatMap (fun j => Sig24.treeSig seed sk layer tree kp (n + 1) j (ds.getD j 0))
  | _, 0 => rfl
  | i, m + 1 => by
    rw [forsSigF, List.range'_succ, List.flatMap_cons, forsSigF_eq seed sk layer tree kp n ds (i + 1) m,
      authPathF_eq seed sk layer tree kp i (ds.getD i 0) (n + 1) 0 (n + 1) (by omega)]
    simp only [Sig24.treeSig, Sig24.skB, skV, List.append_assoc]
    rw [Nat.add_comm (ds.getD i 0) (i * 2 ^ (n + 1))]

theorem forsSigF0 (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (n : Nat) (ds : List Nat) (m : Nat) :
    forsSigF seed sk layer tree kp 3#32 kp n ds 0 m = Sig24.forsSigL seed sk layer tree kp (n + 1) ds m := by
  rw [forsSigF_eq, Sig24.forsSigL, List.range_eq_range']

theorem b2_length (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, (Spec.base2bGo x b out inp bits total).length = out := by
  intro out
  induction out with
  | zero => intros; rfl
  | succ o ih => intros; simp [Spec.base2bGo, ih]

theorem b2_lt (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ Spec.base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [Spec.base2bGo] at hv
  | succ o ih =>
    intro inp bits total v hv
    simp only [Spec.base2bGo, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ hv

theorem forsSigF_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp ty kq : BitVec 32) (n : Nat) (ds : List Nat) :
    ∀ i m, (forsSigF seed sk layer tree kp ty kq n ds i m).length = m * (24 + 24 * (n + 1))
  | _, 0 => by simp [forsSigF]
  | i, m + 1 => by
    rw [forsSigF, List.length_append, List.length_append, skV_length, authPathF_length,
      forsSigF_length seed sk layer tree kp ty kq n ds (i + 1) m, Nat.add_mul, Nat.one_mul]
    generalize m * (24 + 24 * (n + 1)) = X
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem forest (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22e024#64 (Fors24.fors24Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (md : BitVec 64) (bytes : List (BitVec 8)) (n m off : Nat) (hn : n + 1 < 24)
    (hbl : bytes.length < 2 ^ 32) (hk : m + 1 < 2 ^ 20)
    (hL : ((n + 1) * (m + 1) + 7) / 8 ≤ bytes.length) (hka : (m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32)
    (hoff : off + 24 * (m + 1) + 48 + 4 * ((m + 1) * (24 + 24 * (n + 1))) ≤ 0x1000000)
    (s : State) (tree u32 u48 w0 v0 v1 v2 v3 v4 v6 v29 r w20 w21 : BitVec 64)
    (layer typ kq w2 w3 v5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22d4c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = w20) (hx21 : s.readReg64 (.gpr 22#5) = w21)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (m + 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' dp : BitVec 64) (off0' off' : Nat) (Lft : SepProp),
      off ≤ off0' → off0' ≤ off + 24 * (m + 1) + 48 →
      VIo off0' cap' ((m + 1) * (24 + 24 * (n + 1))) off' ptr' →
      s'.pc = 0x22d268#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = w20 → s'.readReg64 (.gpr 21#5) = v29 → s'.readReg64 (.gpr 22#5) = w21 →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((m + 1) * (24 + 24 * (n + 1))) →
      s'.readReg64 (.gpr 24#5) = ptr' →
      KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 56#64) ↦₆₄ w20) ∗ ((s.sp + 40#64) ↦₆₄ w21) ∗
         (memRegion (s.sp + 648#64) 32 ∗
          VMo (s.sp + 856#64) off0' cap' ptr' off'
            (forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)
              0 (m + 1)) ∗
          ((s.sp + 872#64) ↦₆₄ BitVec.ofNat 64 ((m + 1) * (24 + 24 * (n + 1)))) ∗
          memRegion (s.sp + 408#64) 24 ∗
          ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
          ((s.sp + 80#64) ↦₆₄ tree) ∗ ((s.sp + 104#64) ↦₃₂ kq) ∗
          Lft ∗ Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗
          At (s.sp + 440#64) layer tree typ kq w2 w3 ∗
          ((s.sp + 88#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 48#64) ↦₆₄ r) ∗
          (md ↦ₛ bytes) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ u32) ∗ ((s.sp + 56#64) ↦₆₄ u48) ∗
       ((s.sp + 648#64) ↦₆₄ 0#64) ∗ ((s.sp + 656#64) ↦₆₄ 4#64) ∗ ((s.sp + 664#64) ↦₆₄ w0) ∗
       HeapAt off ∗ (md ↦ₛ bytes) ∗
       Xmss16.Cells (s.sp + 440#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 856#64) ↦₆₄ v0) ∗ ((s.sp + 864#64) ↦₆₄ v1) ∗ ((s.sp + 872#64) ↦₆₄ v2) ∗
       ((s.sp + 48#64) ↦₆₄ v3) ∗ ((s.sp + 80#64) ↦₆₄ v4) ∗ ((s.sp + 104#64) ↦₃₂ v5) ∗
       ((s.sp + 88#64) ↦₆₄ v6) ∗ memRegion (s.sp + 672#64) 8 ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗
       memRegion (s.sp + 408#64) 24 ∗ ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 5968 ∗ F) post := by
  have hdl := b2_length bytes (n + 1) (m + 1) 0 0 0
  rw [SignWide.stackSplit s.sp 5968 112 (by omega) (by omega)]
  refine sepWP_of_pre_eq ?_ (sb2b hgo md bytes (n + 1) (m + 1) off hn (by omega) hbl (by omega) hk
    (by omega) hL s w20 w21 u32 u48 w0
    (Xmss16.Cells (s.sp + 440#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 856#64) ↦₆₄ v0) ∗ ((s.sp + 864#64) ↦₆₄ v1) ∗ ((s.sp + 872#64) ↦₆₄ v2) ∗
       ((s.sp + 48#64) ↦₆₄ v3) ∗ ((s.sp + 80#64) ↦₆₄ v4) ∗ ((s.sp + 104#64) ↦₃₂ v5) ∗
       ((s.sp + 88#64) ↦₆₄ v6) ∗ memRegion (s.sp + 672#64) 8 ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗
       memRegion (s.sp + 408#64) 24 ∗ ((s.sp + 240#64) ↦ₛ seed) ∗ ((s.sp + 112#64) ↦ₛ sk) ∗
       Tables ∗ rc ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) (5968 - 112) ∗ F)
    target post hpc hrun hal hx20 hx21 hx25 hx26 hx27 hx28 ?_)
  · frame_perm
  intro s1 dp cap1 g1 off1 hok hpc1 hrun1 hal1 hsp1 h8 hk1
  have hds : ∀ j (h : j < (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length),
      (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)[j] < 2 ^ (n + 1) :=
    fun j h => b2_lt _ _ _ _ _ _ _ (List.getElem_mem h)
  obtain ⟨o1, o2, o3, o4, o5⟩ := hok
  have hlo : off ≤ off1 := by rcases o5 with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> omega
  refine sepWP_of_pre_eq ?_ (forsGo hdr hmc hth hfn seed sk hseed hsk s1 dp tree v0 v1 v2 v3 v4 v6
    r (BitVec.ofNat 64 cap1) (BitVec.ofNat 64 (m + 1)) v29 w20 w21 layer typ kq w2 w3 v5
    (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) n m off1 (by omega) (by omega) hds (by omega) hka
    (by omega)
    (memRegion (dp + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length))
        (4 * cap1 - 4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) g1 ∗ (md ↦ₛ bytes) ∗ F)
    target post hpc1 hrun1 hal1
    (by rw [hk1.1 24#5 (by decide), hx24]) (by rw [hk1.1 25#5 (by decide), hx25])
    (by rw [hk1.1 26#5 (by decide), hx26]) ?_)
  · rw [hsp1, SignWide.stackSplit s.sp 5968 112 (by omega) (by omega)]
    simp only [VecMemS]
    frame_perm
  intro s2 cap2 ptr2 off2 hvio hpc2 hrun2 hal2 hsp2 h19 h20 h21 h22 h23 h24 h29 hk2
  refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 dp off1 off2
    ((dp ↦ₛ Sign16.B2.enc (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)) ∗
      memRegion (dp + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length))
        (4 * cap1 - 4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) g1)
    hlo (by omega) hvio hpc2 hrun2 hal2 (hsp2.trans hsp1) h20 h21 h22 h23 h24
    ((KeepRegsV.mono (by simp [KbE]) hk1).trans hk2))
  rw [hsp1]
  frame_perm



end Harness.Shake.Sign24
