import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Begin
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

def treeSig (d : Info) (i dig a : Nat) : List (BitVec 8) :=
  FBatch32.secret d (dig+i*2^a) ++ path d i dig a a

theorem rowLen (d : Info) (i dig a : Nat) : (treeSig d i dig a).length = 32*(a+1) := by
  rw [treeSig,List.length_append,FBatch32.secret_len,path_len];omega

set_option maxRecDepth 26000 in
set_option maxHeartbeats 32000000 in
theorem oneTree (hms : MemsetOk) (hmc : MemcpyOk)
    (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (d : Info) (dp : BitVec 64) (i dig a : Nat) (g : Valid d 32) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (k : Nat) (aux cur : BitVec 64) (loc : Local d s.sp) (ha : 0 < a) (hi : i < k) (hk : k ≤ 35)
    (hf : off0+4*(data.length+32*(a+1)) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2239d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x17 : s.readReg64 (.gpr 17#5) = (s.sp + 616#64))
    (x24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 data.length)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (iv d).2.1)
    (x23 : s.readReg64 (.gpr 23#5) = ptr) (vec8 : BitVec.truncate 64 (s.readVReg128 8#5) = (((d.sk.getD 22 0#8) ++ (d.sk.getD 23 0#8) ++ (d.sk.getD 24 0#8) ++ (d.sk.getD 25 0#8)) ++ ((d.sk.getD 18 0#8) ++ (d.sk.getD 19 0#8) ++ (d.sk.getD 20 0#8) ++ (d.sk.getD 21 0#8))))
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data ++ treeSig d i dig a).length off1 ptr1 → t.pc = (if i+1=k then 0x223e04#64 else 0x2239d4#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (i+1) →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((data ++ treeSig d i dig a).length) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = aux →
      t.readReg64 (.gpr 29#5) = cur →
      t.readReg64 (.gpr 17#5) = (s.sp + 616#64) →
      t.readReg64 (.gpr 23#5) = ptr1 →
      t.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (iv d).2.1 → KeepRegsV [20#5, 21#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap1 ptr1 off1 (data ++ treeSig d i dig a) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((data ++ treeSig d i dig a).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 616#64) 256 ∗
       Cached s.sp d dp a k aux cur ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 528#64) off0 cap ptr off data ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 616#64) 256 ∗
       Cached s.sp d dp a k aux cur ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) post := by
  have fit : off0+4*((data ++ FBatch32.secret d (dig+i*2^a)) ++ path d i dig a a).length ≤ 0x1000000 := by
    rw [List.append_assoc,← treeSig,List.length_append,rowLen];exact hf
  refine beginTree hms hmc s ptr off0 cap off data hv (by omega) d dp i dig a g hA hD f k aux cur ha
    F target post hpc hrun hal x17 x24 x22 x25 x23 vec8 ?_
  intro u cap1 ptr1 off1 hv1 up ur ua us u24 u26 u28 u19 u27 u29 u22 u23 u25 ku
  have run := authLoop hms hmc d i dig a (data ++ FBatch32.secret d (dig+i*2^a)) off0 g hA hD f fit a 0 u ptr1 cap1 off1
    (Cached s.sp d dp a k aux cur ∗
       memRegion (s.sp + 648#64) 224 ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗ F) target post (Nat.zero_add a) (by rw [us];exact loc)
  have empty : path d i dig a 0 = [] := rfl
  have row : ((data ++ FBatch32.secret d (dig+i*2^a)) ++ path d i dig a a) = (data ++ treeSig d i dig a) := by rw [List.append_assoc,treeSig]
  simp only [empty,List.append_nil,row,us,ite_eq_right (by omega : (0 : Nat) ≠ a)] at run
  refine Harness.Sha2.Sched.pre_eq ?_ (run hv1 up ur ua u24 u26 u28 u19 u22 u23 ?_)
  · frame_perm
  intro v cap2 ptr2 off2 hv2 vp vr va vs vl vm kv
  refine Harness.Sha2.Sched.pre_eq ?_ (nextTree v i a (data ++ treeSig d i dig a).length k aux cur
    hi hk (VMo (s.sp + 528#64) off0 cap2 ptr2 off2 (data ++ treeSig d i dig a) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((data ++ treeSig d i dig a).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 616#64) 32 ∗
       memRegion (s.sp + 648#64) 224 ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 dig) ∗
       ((s.sp + 76#64) ↦₃₂ ((d.sk.getD 30 0#8) ++ (d.sk.getD 31 0#8) ++ 128#8 ++ 0#8)) ∗
       ((s.sp + 80#64) ↦₆₄ (0x3b0#32 ++ 0x0#32)) ∗
       ((s.sp + 88#64) ↦₃₂ (iv d).2.1) ∗
       ((s.sp + 92#64) ↦₃₂ ((d.sk.getD 26 0#8) ++ (d.sk.getD 27 0#8) ++ (d.sk.getD 28 0#8) ++ (d.sk.getD 29 0#8))) ∗
       ((s.sp + 96#64) ↦₆₄ (((d.sk.getD 6 0#8) ++ (d.sk.getD 7 0#8) ++ (d.sk.getD 8 0#8) ++ (d.sk.getD 9 0#8)) ++ ((d.sk.getD 2 0#8) ++ (d.sk.getD 3 0#8) ++ (d.sk.getD 4 0#8) ++ (d.sk.getD 5 0#8)))) ∗
       ((s.sp + 104#64) ↦₆₄ (((d.sk.getD 14 0#8) ++ (d.sk.getD 15 0#8) ++ (d.sk.getD 16 0#8) ++ (d.sk.getD 17 0#8)) ++ ((d.sk.getD 10 0#8) ++ (d.sk.getD 11 0#8) ++ (d.sk.getD 12 0#8) ++ (d.sk.getD 13 0#8)))) ∗
       ((s.sp + 124#64) ↦₃₂ ((d.tree).extractLsb' 0 8 ++ 6#8 ++ (d.kp).extractLsb' 24 8 ++ (d.kp).extractLsb' 16 8)) ∗
       ((s.sp + 128#64) ↦₃₂ ((d.tree).extractLsb' 32 8 ++ (d.tree).extractLsb' 24 8 ++ (d.tree).extractLsb' 16 8 ++ (d.tree).extractLsb' 8 8)) ∗
       ((s.sp + 132#64) ↦₃₂ (0#8 ++ (d.tree).extractLsb' 56 8 ++ (d.tree).extractLsb' 48 8 ++ (d.tree).extractLsb' 40 8)) ∗
       ((s.sp + 136#64) ↦₃₂ ((d.kp).extractLsb' 8 8 ++ (d.kp).extractLsb' 0 8 ++ 0#8 ++ 0#8)) ∗
       ((s.sp + 140#64) ↦₃₂ (0#16 ++ ((d.sk.getD 1 0#8) ++ (d.sk.getD 0 0#8)))) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 a) ∗
       ((s.sp + 160#64) ↦₆₄ dp) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       ((s.sp + 184#64) ↦₃₂ (iv d).2.2.2.2.2.2.2) ∗
       ((s.sp + 188#64) ↦₃₂ (iv d).2.2.2.2.2.2.1) ∗
       ((s.sp + 192#64) ↦₃₂ (iv d).2.2.2.2.2.1) ∗
       ((s.sp + 196#64) ↦₃₂ (iv d).2.2.2.2.1) ∗
       ((s.sp + 200#64) ↦₃₂ (iv d).2.2.2.1) ∗
       ((s.sp + 216#64) ↦₃₂ (iv d).2.2.1) ∗
       ((s.sp + 4936#64) ↦₃₂ (iv d).1) ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗ F) target post vp vr va ((kv.1 24#5 (by decide)).trans u24) vl ((kv.1 27#5 (by decide)).trans u27) ((kv.1 29#5 (by decide)).trans u29) ?_)
  · rw [vs,Cached];frame_perm
  intro t tp tr ta ts t24 t22 t27 t26 t28 t29 t17 kt
  rw [vs] at t17
  refine Harness.Sha2.Sched.pre_eq ?_ (next t cap2 ptr2 off2 hv2 tp tr ta (ts.trans vs)
    t24 t22 t27 t26 t28 t29 t17 ((kt.1 23#5 (by decide)).trans vm) (((kt.1 25#5 (by decide)).trans (kv.1 25#5 (by decide))).trans u25)
    (ku.trans ((KeepRegsV.mono (by decide) kv).trans (KeepRegsV.mono (by decide) kt))))
  rw [vs,Cached,memRegion_split' (b := (s.sp + 616#64)) (N := 256) (n := 32) (k := 224)
      (b' := (s.sp + 648#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)];frame_perm

end Harness.Sha2.Sign32
