import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24FromDigest
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors24Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy24Forest
import Harness.Shake.Sign16Blk3
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
set_option maxRecDepth 24000 in
set_option maxHeartbeats 28000000 in
theorem digestBody (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (p : Spec.Params) (v : Profile p) (P out md : BitVec 64) (dg : List (BitVec 8)) (r pk sk : List (BitVec 8)) (hpk : pk.length = 24) (hsk : sk.length = 24) (hr : r.length = 24)
    (hdg : dg.length = p.m) (hsz : p.sigBytes < 65536)
    (lo : Nat) (hf : lo + 2964000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21bf94#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = P)
    (x23 : s.readReg64 (.gpr 23#5) = out)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      0 < (fromDigest p r dg pk sk).length ∧ (fromDigest p r dg pk sk).length < 65536 →
      (fromDigest p r dg pk sk).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x21cc4c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((fromDigest p r dg pk sk).length)) ∗
       (newPtr1 pos ↦ₛ (fromDigest p r dg pk sk)) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 496#64) 120 ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 260#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 276#64) 12 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 292#64) 12 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 308#64) 12 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 324#64) 12 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 484#64) 4 ∗
       memRegion (s.sp + 488#64) 4 ∗
       memRegion (s.sp + 492#64) 4 ∗
       memRegion (s.sp + 616#64) 24 ∗
       memRegion (s.sp + 640#64) 24 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       memRegion (s.sp + 688#64) 8 ∗
       memRegion (s.sp + 696#64) 8 ∗
       memRegion (s.sp + 704#64) 8 ∗
       memRegion (s.sp + 712#64) 8 ∗
       memRegion (s.sp + 720#64) 4256 ∗
       memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗
       memRegion (s.sp + 5000#64) 232 ∗
       memRegion (s.sp + 5232#64) 4032 ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Zeros ∗
       Fifteens ∗
       Ones ∗
       BitLanes ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       Shake.Sign16.TypS ∗
       memRegion out 24 ∗
       (0x1244672#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg24.IV ∗
       Work s.sp ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       HeapAt lo ∗
       ((s.sp + 448#64) ↦₆₄ md) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
       (md ↦ₛ dg) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (bigEndian s p v P out md dg hdg
    (memRegion (s.sp + 32#64) 8 ∗
       memRegion (s.sp + 40#64) 8 ∗
       memRegion (s.sp + 48#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 464#64) 8 ∗
       memRegion (s.sp + 472#64) 8 ∗
       memRegion (s.sp + 480#64) 4 ∗
       memRegion (s.sp + 484#64) 4 ∗
       memRegion (s.sp + 488#64) 4 ∗
       memRegion (s.sp + 492#64) 4 ∗
       memRegion (s.sp + 688#64) 8 ∗
       memRegion (s.sp + 696#64) 8 ∗
       memRegion (s.sp + 704#64) 8 ∗
       memRegion (s.sp + 712#64) 8 ∗
       memRegion (s.sp + 4976#64) 8 ∗
       memRegion (s.sp + 4984#64) 8 ∗
       memRegion (s.sp + 4992#64) 8 ∗
       memRegion (s.sp + 496#64) 120 ∗
       (0x1244672#64 ↦ₛ pk) ∗
       KTab ∗
       (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       Kg24.IV ∗
       Work s.sp ∗
       Shake.Sign16.TypS ∗
       memRegion s.sp 8 ∗
       memRegion (s.sp + 24#64) 8 ∗
       memRegion (s.sp + 60#64) 4 ∗
       memRegion (s.sp + 64#64) 8 ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 84#64) 4 ∗
       memRegion (s.sp + 88#64) 4 ∗
       memRegion (s.sp + 92#64) 4 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 120#64) 4 ∗
       memRegion (s.sp + 124#64) 4 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 4 ∗
       memRegion (s.sp + 140#64) 4 ∗
       memRegion (s.sp + 144#64) 4 ∗
       memRegion (s.sp + 148#64) 12 ∗
       memRegion (s.sp + 160#64) 4 ∗
       memRegion (s.sp + 164#64) 12 ∗
       memRegion (s.sp + 176#64) 4 ∗
       memRegion (s.sp + 180#64) 12 ∗
       memRegion (s.sp + 192#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       memRegion (s.sp + 208#64) 8 ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 256#64) 4 ∗
       memRegion (s.sp + 260#64) 4 ∗
       memRegion (s.sp + 268#64) 4 ∗
       memRegion (s.sp + 272#64) 4 ∗
       memRegion (s.sp + 276#64) 12 ∗
       memRegion (s.sp + 288#64) 4 ∗
       memRegion (s.sp + 292#64) 12 ∗
       memRegion (s.sp + 304#64) 4 ∗
       memRegion (s.sp + 308#64) 12 ∗
       memRegion (s.sp + 320#64) 4 ∗
       memRegion (s.sp + 324#64) 12 ∗
       memRegion (s.sp + 336#64) 8 ∗
       memRegion (s.sp + 344#64) 8 ∗
       memRegion (s.sp + 352#64) 8 ∗
       memRegion (s.sp + 360#64) 8 ∗
       memRegion (s.sp + 368#64) 8 ∗
       memRegion (s.sp + 376#64) 8 ∗
       memRegion (s.sp + 616#64) 24 ∗
       memRegion (s.sp + 640#64) 24 ∗
       memRegion (s.sp + 664#64) 8 ∗
       memRegion (s.sp + 672#64) 8 ∗
       memRegion (s.sp + 680#64) 8 ∗
       memRegion (s.sp + 720#64) 4256 ∗
       memRegion (s.sp + 5000#64) 232 ∗
       memRegion (s.sp + 5232#64) 4032 ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Zeros ∗
       Fifteens ∗
       Ones ∗
       BitLanes ∗
       (0x200210#64 ↦₆₄ᵣ 0#64) ∗ (0x200218#64 ↦₆₄ᵣ 0x37000000000#64) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       HeapAt lo ∗
       memRegion out 24 ∗ F) target post hpc hrun hal x22 x23 ?_)
  · frame_perm
  intro u up ur ua us u8 u9 u11 u26 u27 u28 u29 u20 u22 u23 ku
  refine Harness.Sha2.Sched.pre_eq ?_ (fromIndices hms hmc u p v P out md dg r pk sk hpk hsk hr
    hdg hsz lo hf (((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s.sp + 448#64) ↦₆₄ md) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗ F) target post up ur ua u8 u9 u11 u26 u27 u28 u29 u20 u22 u23 ?_)
  · rw [us];frame_perm
  intro t C pos J size c room tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J ∗ ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       ((s.sp + 448#64) ↦₆₄ md) ∗
       ((s.sp + 456#64) ↦₆₄ BitVec.ofNat 64 p.m)) size c room tp tr ta
    (ts.trans us) (ct.trans ku))
  frame_perm

end Harness.Sha2.Sign24
