/- The linked signer executes every layer of the hypertree. At the top only the signature is observable. -/
import Harness.Shake.Sign24Iteration
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps
  Harness.Adrs Harness.Alloc
open Harness.Shake.Start24

namespace Harness.Shake.Sign24

arm64_proof_prelude

open Harness.Shake.Sign16 (VJg mod_lt32)

abbrev hyper (seed sk : List (BitVec 8)) (hp L count : Nat)
    (data msg : List (BitVec 8)) (t leaf : Nat) : List (BitVec 8) :=
  ((List.range' L count).foldl (Sig24.htStepS seed sk hp) (data,msg,t,leaf)).1

theorem hyper_one (seed sk : List (BitVec 8)) (hp L : Nat) (data msg : List (BitVec 8)) (t leaf : Nat) :
    hyper seed sk hp L 1 data msg t leaf = data ++ xs seed sk (BitVec.ofNat 64 t) L leaf hp msg := by
  unfold hyper
  rw [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]; rfl

theorem hyper_more (seed sk : List (BitVec 8)) (hp L k d : Nat) (data msg : List (BitVec 8))
    (t leaf : Nat) (hd : L+1 < d) :
    hyper seed sk hp L (k+1) data msg t leaf =
      hyper seed sk hp (L+1) k (data ++ xs seed sk (BitVec.ofNat 64 t) L leaf hp msg)
        (nextRoot seed sk msg t L leaf hp d) (t >>> hp) (t % 2^hp) := by
  unfold hyper nextRoot recovered
  rw [ite_eq_left hd, List.range'_succ, List.foldl_cons]; rfl

theorem hyper_length (seed sk : List (BitVec 8)) (hp : Nat) :
    ∀ (k L : Nat) (data msg : List (BitVec 8)) (t leaf : Nat),
      (hyper seed sk hp L k data msg t leaf).length = data.length + k * xl hp := by
  intro k
  induction k with
  | zero => intro L data msg t leaf; simp [hyper]
  | succ k ih =>
    intro L data msg t leaf
    rw [hyper_more seed sk hp L k (L+2) data msg t leaf (by omega),
      ih, List.length_append, xl_eq, Nat.succ_mul]; omega

set_option maxRecDepth 32000 in
set_option maxHeartbeats 32000000 in
theorem htLoop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hs : subroutine_ok Harness.Text.textProg 0x22e8e8#64 start24Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22dec8#64 Thash24.thash24Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x21f0fc#64 WDig24.wdig24Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22eb08#64 (Xmss24.xmss24Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22ee88#64 Xpk24.xpk24Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 24) (hsk : sk.length = 24)
    (d hp M : Nat) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hframe : Xmss24.frameN hp ≤ 10000) (hd : d < 2^32)
    (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (k L : Nat) (s : State) (msg data : List (BitVec 8)) (ptr : BitVec 64) (z : BitVec 32)
      (t leaf off cap : Nat) (F : SepProp),
    L + (k+1) = d → t < 2^64 → leaf < 2^32 → msg.length = 24 →
    VJg (xl hp) cap data.length → data.length + (k+1) * xl hp ≤ M →
    off + (k+1) * need hp M ≤ 0x1000000 →
    s.pc = 0x22d590#64 → s.status = .Running → s.spAligned = true → LayerRegs s L →
    (∀ (sf : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (w : BitVec 32) (J : SepProp)
        (next : List (BitVec 8)) (t' leaf' : Nat),
      VJg (xl hp) cap' (hyper seed sk hp L (k+1) data msg t leaf).length →
      off ≤ off' → off' ≤ off + (k+1) * need hp M →
      sf.pc = 0x22dbe4#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (hyper seed sk hp L (k+1) data msg t leaf).length →
      LayerRegs sf d → KeepRegsV KLayer s sf →
      SepWP Harness.Text.textProg target sf
        (LInv s.sp seed sk next (hyper seed sk hp L (k+1) data msg t leaf)
          t' leaf' hp d off' cap' ptr' w ∗ J ∗ F) post) →
    SepWP Harness.Text.textProg target s (LInv s.sp seed sk msg data t leaf hp d off cap ptr z ∗ F) post := by
  intro k
  induction k with
  | zero =>
    intro L s msg data ptr z t leaf off cap F endL ht hf hm hv hM hfit pc run al r hfin
    rw [Nat.zero_add, Nat.one_mul] at hM hfit
    refine layer hdr hmc hs hth hwd hxn hxpk s seed sk msg data hseed hsk hm ptr z t leaf hp L d off cap M
      ht hf hp0 hp32 hframe (by omega) hd hv hM hfit F target post pc run al r ?_
    intro s1 cap1 ptr1 off1 w J hv1 lo hi pc1 run1 al1 sp1 len1 r1 k1
    rw [ite_eq_left (by omega : L+1=d)] at pc1
    rw [show L+1=d by omega] at r1
    simp only [Nat.zero_add, Nat.one_mul, hyper_one, List.length_append, xl_eq] at hfin
    exact hfin s1 cap1 ptr1 off1 w J _ _ _ hv1 lo hi pc1 run1 al1 sp1 len1 r1 k1
  | succ k ih =>
    intro L s msg data ptr z t leaf off cap F endL ht hf hm hv hM hfit pc run al r hfin
    rw [Nat.succ_mul] at hM hfit
    refine layer hdr hmc hs hth hwd hxn hxpk s seed sk msg data hseed hsk hm ptr z t leaf hp L d off cap M
      ht hf hp0 hp32 hframe (by omega) hd hv (by omega) (by omega) F target post pc run al r ?_
    intro s1 cap1 ptr1 off1 w J hv1 lo hi pc1 run1 al1 sp1 len1 r1 k1
    rw [ite_eq_right (by omega : L+1 ≠ d)] at pc1
    have hmore := hyper_more seed sk hp L (k+1) d data msg t leaf (by omega)
    rw [hmore] at hfin
    rw [← sp1]
    refine ih (L+1) s1 _ _ ptr1 w (t >>> hp) (t % 2^hp) off1 cap1 (J ∗ F) (by omega)
      (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht) (mod_lt32 t hp hp32)
      (recovered_length _ _ _ _ _ _ _ _ hm)
      (by rw [List.length_append, xl_eq]; exact hv1)
      (by rw [List.length_append, xl_eq]; omega) (by omega) pc1 run1 al1 r1 ?_
    intro s2 cap2 ptr2 off2 w2 J2 next t' leaf' hv2 lo2 hi2 pc2 run2 al2 sp2 len2 r2 k2
    refine sepWP_of_pre_eq ?_ (hfin s2 cap2 ptr2 off2 w2 (J2 ∗ J) next t' leaf'
      hv2 (by omega) (by rw [Nat.succ_mul (k+1)]; omega)
      pc2 run2 al2 (sp2.trans sp1) len2 r2 (k1.trans k2))
    rw [sp1, sepConj_assoc J2]

end Harness.Shake.Sign24
