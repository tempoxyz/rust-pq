import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Begin
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

def treeSig (d : Info) (i dig a : Nat) : List (BitVec 8) :=
  FBatch24.secret d (dig+i*2^a) ++ path d i dig a a

theorem rowLen (d : Info) (i dig a : Nat) : (treeSig d i dig a).length = 24*(a+1) := by
  rw [treeSig,List.length_append,FBatch24.secret_len,path_len];omega

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem oneTree (hms : MemsetOk) (hmc : MemcpyOk)
    (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (d : Info) (dp : BitVec 64) (i dig a : Nat) (g : Valid d 24) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (k : Nat) (aux : BitVec 64) (loc : Local d s.sp) (ha : 0 < a) (hi : i < k) (hk : k ≤ 35)
    (hf : off0+4*(data.length+24*(a+1)) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cdd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x18 : s.readReg64 (.gpr 18#5) = (s.sp + 4976#64))
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 i)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 data.length)
    (x20 : s.readReg64 (.gpr 20#5) = ptr) (vec8 : True)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data ++ treeSig d i dig a).length off1 ptr1 → t.pc = (if i+1=k then 0x21d1b8#64 else 0x21cdd0#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (i+1) →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((data ++ treeSig d i dig a).length) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = aux →
      t.readReg64 (.gpr 18#5) = (s.sp + 4976#64) →
      t.readReg64 (.gpr 20#5) = ptr1 → KeepRegsV [21#5, 28#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 (data ++ treeSig d i dig a) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((data ++ treeSig d i dig a).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 256 ∗
       Cached s.sp d dp a k aux ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 664#64) off0 cap ptr off data ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 256 ∗
       Cached s.sp d dp a k aux ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post := by
  have fit : off0+4*((data ++ FBatch24.secret d (dig+i*2^a)) ++ path d i dig a a).length ≤ 0x1000000 := by
    rw [List.append_assoc,← treeSig,List.length_append,rowLen];exact hf
  refine beginTree hms hmc s ptr off0 cap off data hv (by omega) d dp i dig a g hA hD f k aux ha
    F target post hpc hrun hal x18 x25 x26 x23 x20 vec8 ?_
  intro u cap1 ptr1 off1 hv1 up ur ua us u25 u24 u19 u22 u26 u27 u29 u23 u20 ku
  have run := authLoop hms hmc d i dig a (data ++ FBatch24.secret d (dig+i*2^a)) off0 g hA hD f fit a 0 u ptr1 cap1 off1
    (Cached s.sp d dp a k aux ∗
       memRegion (s.sp + 5000#64) 232 ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) target post (Nat.zero_add a) (by rw [us];exact loc)
  have empty : path d i dig a 0 = [] := rfl
  have row : ((data ++ FBatch24.secret d (dig+i*2^a)) ++ path d i dig a a) = (data ++ treeSig d i dig a) := by rw [List.append_assoc,treeSig]
  simp only [empty,List.append_nil,row,us,ite_eq_right (by omega : (0 : Nat) ≠ a)] at run
  refine Harness.Sha2.Sched.pre_eq ?_ (run hv1 up ur ua u25 u24 u19 u22 u23 u20 ?_)
  · frame_perm
  intro v cap2 ptr2 off2 hv2 vp vr va vs vl vm kv
  refine Harness.Sha2.Sched.pre_eq ?_ (nextTree v i a (data ++ treeSig d i dig a).length k aux
    hi hk (VMo (s.sp + 664#64) off0 cap2 ptr2 off2 (data ++ treeSig d i dig a) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((data ++ treeSig d i dig a).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 24 ∗
       memRegion (s.sp + 5000#64) 232 ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 60#64) ↦₃₂ ((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 64#64) ↦₆₄ (0x0#32 ++ 0x0#32)) ∗
       ((s.sp + 72#64) ↦₆₄ (0x370#32 ++ 0x0#32)) ∗
       ((s.sp + 84#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 120#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 144#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 160#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 176#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 224#64) ↦₆₄ dp) ∗
       ((s.sp + 256#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 268#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 272#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 288#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 304#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 320#64) ↦₃₂ (iv d).1) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗ F) target post vp vr va ((kv.1 25#5 (by decide)).trans u25) vl ((kv.1 26#5 (by decide)).trans u26) ((kv.1 27#5 (by decide)).trans u27) ((kv.1 29#5 (by decide)).trans u29) ?_)
  · rw [vs,Cached];frame_perm
  intro t tp tr ta ts t25 t23 t26 t27 t29 t18 kt
  rw [vs] at t18
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap2 ptr2 off2 hv2 tp tr ta (ts.trans vs)
    t25 t23 t26 t27 t29 t18 ((kt.1 20#5 (by decide)).trans vm)
    (ku.trans ((KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) kt))))
  rw [vs,Cached,memRegion_split' (b := (s.sp + 4976#64)) (N := 256) (n := 24) (k := 232)
      (b' := (s.sp + 5000#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm

end Harness.Sha2.Sign24
