import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24One
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Shake.Fpk16Tree
import Harness.Shake.Fpk16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

def forest (d : Info) (ds : List Nat) (a k : Nat) : List (BitVec 8) :=
  (List.range k).flatMap fun i => treeSig d i ds[i]! a

theorem forest_len (d : Info) (ds : List Nat) (a k : Nat) : (forest d ds a k).length = 24*(a+1)*k :=
  flat_length _ (fun i => rowLen d i ds[i]! a) k

theorem forest_succ (d : Info) (ds : List Nat) (a i : Nat) :
    forest d ds a (i+1) = forest d ds a i ++ treeSig d i ds[i]! a := by
  simp only [forest,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem treeFits {i a : Nat} (hi : i < 35) (ha : a ≤ 14) : Fits i a :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (show i+1 ≤ 35 by omega)
    (Nat.pow_le_pow_right (by decide : 0 < 2) ha)) (by decide)

theorem forest_ref (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 24)
    (ha : p.a ≤ 14) (hk : p.k ≤ 35) (d : Info) (g : Valid d 24) (md : List (BitVec 8))
    (ad : Spec.Adrs) (hl : ad.layer = 0) (ht : ad.tree = d.tree.toNat)
    (hy : ad.typ = 3) (hkp : ad.keypair = d.kp.toNat) :
    forest d (Spec.base2b md p.a p.k) p.a p.k = Spec.forsSign p md d.sk d.pk ad := by
  unfold forest Spec.forsSign
  dsimp only
  rw [List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten; apply List.map_congr_left
  intro i hi
  have z := List.mem_range.mp hi
  let ds := Spec.base2b md p.a p.k
  have hd : i < ds.length := by unfold ds Spec.base2b; rw [Shake.Fpk16.b2bGo_length];exact z
  have hD : ds[i]! < 2^p.a := by
    apply Shake.Fpk16.b2bGo_lt md p.a p.k 0 0 0
    rw [getElem!_pos ds i hd]
    exact List.getElem_mem hd
  have f := treeFits (Nat.lt_of_lt_of_le z hk) ha
  have small : ds[i]! + i*2^p.a < 2^32 := by
    unfold Fits at f; rw [Nat.succ_mul] at f; omega
  rw [treeSig,FBatch24.sk_ref p hf hn g _ small ad hl ht hkp,Nat.add_comm ds[i]!]
  apply congrArg (_ ++ ·)
  rw [path,List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten; apply List.map_congr_left
  intro j hj
  have lt := List.mem_range.mp hj
  exact FBatch24.reference p hf hn g ad hl ht hy hkp (siblingFits i _ _ j hD f lt) (by omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 22000000 in
theorem forestLoop (hms : MemsetOk) (hmc : MemcpyOk) (d : Info) (dp : BitVec 64)
    (ds : List Nat) (a off0 : Nat) (k : Nat) (aux : BitVec 64) (g : Valid d 24)
    (hA : a ≤ 14) (ha : 0 < a) (hk : k ≤ 35) (hd : ds.length = k)
    (hD : ∀ v ∈ ds, v < 2^a) (hf : off0 + 4*(forest d ds a k).length ≤ 0x1000000)
    (r : Nat) : ∀ (i : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i+r=k → 0 < r → Local d s.sp → VIo off0 cap (forest d ds a i).length off ptr →
    s.pc = 0x21cdd0#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 18#5) = (s.sp + 4976#64) →
      s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (forest d ds a i).length →
      s.readReg64 (.gpr 20#5) = ptr → True →
    (∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (forest d ds a k).length off1 ptr1 → t.pc = 0x21d1b8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((forest d ds a k).length) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = aux →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 20#5) = ptr1 → KeepRegsV [21#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 (forest d ds a k) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((forest d ds a k).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 256 ∗
       Cached s.sp d dp a k aux ∗
       (dp ↦ₛ Shake.Fpk16.enc ds) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 664#64) off0 cap ptr off (forest d ds a i) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((forest d ds a i).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 256 ∗
       Cached s.sp d dp a k aux ∗
       (dp ↦ₛ Shake.Fpk16.enc ds) ∗ F) post := by
  induction r with
  | zero => intro i s ptr cap off F target post h hr;omega
  | succ r ih =>
    intro i s ptr cap off F target post h hr loc hv hp hu hal x18 x25 x26 x23 x20 vec8 next
    have hi : i < ds.length := by omega
    have hdi : ds[i]! < 2^a := hD _ (by rw [getElem!_pos ds i hi];exact List.getElem_mem hi)
    have room : off0 + 4*((forest d ds a i).length+24*(a+1)) ≤ 0x1000000 := by
      rw [forest_len] at hf ⊢
      have := Nat.mul_le_mul_left (24*(a+1)) (by omega : i+1 ≤ k)
      rw [Nat.mul_succ] at this;omega
    have split := Shake.Fpk16.enc_focus dp ds i hi
    rw [← Shake.Fpk16.shl2 i (by omega),← getElem!_pos ds i hi] at split
    refine Harness.Sha2.Sched.pre_eq ?_ (oneTree hms hmc s ptr off0 cap off (forest d ds a i) hv d dp i ds[i]! a g hA hdi
      (treeFits (by omega) hA) k aux loc ha (by omega) hk room
      ((dp ↦ₛ Shake.Fpk16.enc (ds.take i)) ∗
       ((dp + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ Shake.Fpk16.enc (ds.drop (i+1))) ∗ F) target post hp hu hal x18 x25 x26 x23 x20 vec8 ?_)
    · rw [split];frame_perm
    intro u c p o vi up ur ua us u25 u23 u26 u27 u29 u18 u20 ku
    rw [← forest_succ] at vi u23
    by_cases done : i+1=k
    · rw [ite_eq_left done] at up
      clear hd h
      subst k
      refine Harness.Sha2.Sched.pre_eq ?_ (next u c p o vi up ur ua us u25 u23 u26 u27 u29 u18 u20 ku)
      rw [split,forest_succ];frame_perm
    · rw [ite_eq_right done] at up
      refine Harness.Sha2.Sched.pre_eq ?_ (ih (i+1) u p c o F target post (by omega) (by omega) (by rw [us];exact loc)
        vi up ur ua (by rw [us];exact u18) u25 u26 u23 u20
        trivial ?_)
      · rw [us,split,forest_succ];frame_perm
      intro t cap1 ptr1 off1 hv1 tp tr ta ts t25 t23 t26 t27 t29 t18 t20 kt
      rw [us] at t18
      refine Harness.Sha2.Sched.pre_eq ?_ (next t cap1 ptr1 off1 hv1 tp tr ta (ts.trans us)
        t25 t23 t26 t27 t29 t18 t20 (ku.trans kt))
      rw [us]

end Harness.Sha2.Sign24
