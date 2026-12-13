import Harness.Sha2.Sign32Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign32Ready
import Harness.Sha2.Sign32Forest
import Harness.Sha2.FBatch32Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign32FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors32Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRecycle
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg32 Harness.Sha2.FTree Harness.Sha2.Kg32
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign32 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule31_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 30000000 in
theorem plant (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (d : Info) (dp : BitVec 64) (a k : Nat) (aux cur : BitVec 64)
    (ds : List Nat) (lo c gap off0 : Nat) (hd : ds.length = k)
    (hD : ∀ v ∈ ds, v < 2^a) (v : Shake.Sign16.B2.VecOk dp k c lo gap off0)
    (g : Valid d 32) (loc : Local d s.sp) (hA : a ≤ 14) (ha : 0 < a)
    (hk : k ≤ 35) (hk0 : 0 < k) (hf : off0 + 4*(forest d ds a k).length ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x223864#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k)
    (x28 : s.readReg64 (.gpr 28#5) = aux)
    (x29 : s.readReg64 (.gpr 29#5) = cur)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (forest d ds a k).length off1 ptr1 → t.pc = 0x223e04#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((forest d ds a k).length) →
      t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 k →
      t.readReg64 (.gpr 28#5) = aux →
      t.readReg64 (.gpr 29#5) = cur →
      t.readReg64 (.gpr 23#5) = ptr1 → (∀ r ∈ [20#5, 21#5], t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧ (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 528#64) off0 cap1 ptr1 off1 (forest d ds a k) ∗
       ((s.sp + 544#64) ↦₆₄ BitVec.ofNat 64 ((forest d ds a k).length)) ∗
       Work s.sp ∗
       Env d ∗
       memRegion (s.sp + 616#64) 256 ∗
       Cached s.sp d dp a k aux cur ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       memRegion (newPtr1 lo) (off0-lo) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 56#64) 8 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 76#64) 4 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 4 ∗
       memRegion (s.sp + 132#64) 4 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 184#64) 4 ∗
       memRegion (s.sp + 188#64) 4 ∗
       memRegion (s.sp + 192#64) 4 ∗
       memRegion (s.sp + 196#64) 4 ∗
       memRegion (s.sp + 200#64) 4 ∗
       memRegion (s.sp + 216#64) 4 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 528#64) 8 ∗
       memRegion (s.sp + 536#64) 8 ∗
       memRegion (s.sp + 544#64) 8 ∗
       memRegion (s.sp + 4936#64) 4 ∗
       (Env d ∗
       ((s.sp + 624#64) ↦₆₄ dp) ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64)) ∗
       ((s.sp + 168#64) ↦₃₂ BitVec.ofNat 32 a) ∗
       memRegion (s.sp + 172#64) 4 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       HeapAt off0 ∗
       (dp ↦ₛ Shake.Fpk16.enc ds) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗
       ((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 640#64) 232 ∗
       Work s.sp ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (ready s d dp a k aux cur off0 g loc (by omega)
    ((dp ↦ₛ Shake.Fpk16.enc ds) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗
       ((s.sp + 616#64) ↦₆₄ BitVec.ofNat 64 c) ∗
       ((s.sp + 632#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 640#64) 232 ∗
       Work s.sp ∗ F) target post hpc hrun hal x27 x26 x28 x29 ?_)
  · frame_perm
  intro u up ur ua us u17 u24 u22 u25 u23 ku vu
  refine SepWP.weaken_pre ?_ (forestLoop hms hmc d dp ds a off0 k aux cur g hA ha hk hd hD hf k 0 u 1#64 0 off0
    (memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       (0x2001d0#64 ↦₆₄ᵣ 0x3b000000000#64) ∗
       memRegion (dp + BitVec.ofNat 64 (4*ds.length)) (4*c-4*ds.length) ∗
       memRegion (newPtr1 lo) gap ∗ F) target post (Nat.zero_add k) hk0 (by rw [us];exact loc)
    (vmo_empty (s.sp + 528#64) off0 (by omega)).1 up ur ua (by rw [us];exact u17) u24 u22 u25 u23 vu ?_)
  · refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 616#64) (BitVec.ofNat 64 c)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 624#64) (dp)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 632#64) (BitVec.ofNat 64 k)) ?_
    refine Entails.of_eq ?_
    have nil : forest d ds a 0 = [] := rfl
    rw [us,nil,memRegion_split' (b := (s.sp + 616#64)) (N := 256) (n := 8) (k := 248)
      (b' := (s.sp + 624#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 624#64)) (N := 248) (n := 8) (k := 240)
      (b' := (s.sp + 632#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 632#64)) (N := 240) (n := 8) (k := 232)
      (b' := (s.sp + 640#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    show _ = _
    frame_perm
  intro t cap1 ptr1 off1 hv tp tr ta ts t24 t22 t27 t26 t28 t29 t17 t23 t25 kt
  refine SepWP.weaken_pre ?_ (next t cap1 ptr1 off1 hv tp tr ta (ts.trans us)
    t22 t27 t26 t28 t29 t23 ⟨fun r h => (kt.1 r h).trans (ku.1 r h),(congrArg Prod.snd kt.2.2).trans ku.2⟩)
  refine Mgf.ent1 (by sep_focus) (Signing.recycle lo c gap off0 dp ds
    (by rw [hd];exact v) (by omega)) ?_
  refine Entails.of_eq ?_
  rw [us];frame_perm

end Harness.Sha2.Sign32
