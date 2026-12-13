import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Ready
import Harness.Sha2.Sign24Forest
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRecycle
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem plant (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux : BitVec 64)
    (ds : List Nat) (lo c gap off0 : Nat) (hd : ds.length = k)
    (hD : ∀ v ∈ ds, v < 2^a) (v : Shake.Sign16.B2.VecOk dp k c lo gap off0)
    (g : Valid d 24) (loc : Local d s.sp) (hA : a ≤ 14) (ha : 0 < a)
    (hk : k ≤ 35) (hk0 : 0 < k) (hf : off0 + 4*(forest d ds a k).length ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21cc70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k)
    (x29 : s.readReg64 (.gpr 29#5) = aux)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (forest d ds a k).length off1 ptr1 → t.pc = 0x21d1b8#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ((forest d ds a k).length) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 29#5) = aux →
      t.readReg64 (.gpr 20#5) = ptr1 → (∀ r ∈ [21#5, 28#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 664#64) off0 cap1 ptr1 off1 (forest d ds a k) ∗
       ((s.sp + 680#64) ↦₆₄ BitVec.ofNat 64 ((forest d ds a k).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 4976#64) 256 ∗
       Cached s.sp d dp a k aux ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       (Env d ∗
       ((s.sp + 4984#64) ↦₆₄ dp) ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64)) ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       HeapAt off0 ∗
       (dp ↦ₛ Shake.Fpk16.enc ds) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗
       ((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 5000#64) 232 ∗
       Work s.sp ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ready s d dp a k aux off0 g loc (by omega)
    ((dp ↦ₛ Shake.Fpk16.enc ds) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗
       ((s.sp + 4976#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 4992#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 5000#64) 232 ∗
       Work s.sp ∗ F) target post hpc hrun hal x26 x27 x29 ?_)
  · frame_perm
  intro u up ur ua us u18 u25 u26 u23 u20 ku vu
  refine SepWP.weaken_pre ?_ (forestLoop hms hmc d dp ds a off0 k aux g hA ha hk hd hD hf k 0 u 1#64 0 off0
    (memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗ F) target post (Nat.zero_add k) hk0 (by rw [us];exact loc)
    (vmo_empty (s.sp + 664#64) off0 (by omega)).1 up ur ua (by rw [us];exact u18) u25 u26 u23 u20 vu ?_)
  · refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4976#64) (BitVec.ofNat 64 c)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4984#64) (dp)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 4992#64) (BitVec.ofNat 64 k)) ?_
    refine Entails.of_eq ?_
    have nil : forest d ds a 0 = [] := rfl
    rw [us,nil,memRegion_split' (b := (s.sp + 4976#64)) (N := 256) (n := 8) (k := 248)
      (b' := (s.sp + 4984#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4984#64)) (N := 248) (n := 8) (k := 240)
      (b' := (s.sp + 4992#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 4992#64)) (N := 240) (n := 8) (k := 232)
      (b' := (s.sp + 5000#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    show _ = _
    frame_perm
  intro t cap1 ptr1 off1 hv tp tr ta ts t25 t23 t26 t27 t29 t18 t20 kt
  refine SepWP.weaken_pre ?_ (next t cap1 ptr1 off1 hv tp tr ta (ts.trans us)
    t23 t26 t27 t29 t20 ⟨fun r h => (kt.1 r h).trans (ku.1 r h),(congrArg Prod.snd kt.2.2).trans ku.2⟩)
  refine Mgf.ent1 (by sep_focus) (Signing.recycle lo c gap off0 dp ds
    (by rw [hd];exact v) (by omega)) ?_
  refine Entails.of_eq ?_
  rw [us];frame_perm

end Harness.Sha2.Sign24
