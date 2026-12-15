import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Message
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
import Harness.Sha2.Chain16Loop
import Harness.Sha2.SignRegs
import Harness.Sha2.Vfy16Forest
import Harness.Shake.Sign16Blk3
import Harness.Shake.Params16
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude


open Harness.Sha2.Vfy16 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')

/-- Live stack ranges at the digest-to-FORS boundary. -/
def Scratch (sp : BitVec 64) : SepProp :=
      memRegion (sp + 384#64) 112 ∗
       memRegion sp 8 ∗
       memRegion (sp + 16#64) 8 ∗
       memRegion (sp + 24#64) 8 ∗
       memRegion (sp + 32#64) 8 ∗
       memRegion (sp + 40#64) 8 ∗
       memRegion (sp + 48#64) 8 ∗
       memRegion (sp + 56#64) 8 ∗
       memRegion (sp + 68#64) 4 ∗
       memRegion (sp + 72#64) 4 ∗
       memRegion (sp + 76#64) 4 ∗
       memRegion (sp + 80#64) 8 ∗
       memRegion (sp + 88#64) 4 ∗
       memRegion (sp + 92#64) 4 ∗
       memRegion (sp + 96#64) 4 ∗
       memRegion (sp + 100#64) 12 ∗
       memRegion (sp + 112#64) 4 ∗
       memRegion (sp + 116#64) 12 ∗
       memRegion (sp + 128#64) 4 ∗
       memRegion (sp + 132#64) 12 ∗
       memRegion (sp + 144#64) 4 ∗
       memRegion (sp + 148#64) 12 ∗
       memRegion (sp + 160#64) 4 ∗
       memRegion (sp + 164#64) 12 ∗
       memRegion (sp + 176#64) 4 ∗
       memRegion (sp + 180#64) 12 ∗
       memRegion (sp + 200#64) 4 ∗
       memRegion (sp + 204#64) 4 ∗
       memRegion (sp + 208#64) 8 ∗
       memRegion (sp + 216#64) 4 ∗
       memRegion (sp + 220#64) 4 ∗
       memRegion (sp + 224#64) 4 ∗
       memRegion (sp + 228#64) 12 ∗
       memRegion (sp + 240#64) 4 ∗
       memRegion (sp + 244#64) 12 ∗
       memRegion (sp + 256#64) 4 ∗
       memRegion (sp + 260#64) 12 ∗
       memRegion (sp + 272#64) 4 ∗
       memRegion (sp + 276#64) 12 ∗
       memRegion (sp + 352#64) 8 ∗
       memRegion (sp + 360#64) 8 ∗
       memRegion (sp + 368#64) 4 ∗
       memRegion (sp + 372#64) 4 ∗
       memRegion (sp + 376#64) 4 ∗
       memRegion (sp + 380#64) 4 ∗
       memRegion (sp + 496#64) 24 ∗
       memRegion (sp + 520#64) 16 ∗
       memRegion (sp + 536#64) 8 ∗
       memRegion (sp + 544#64) 8 ∗
       memRegion (sp + 552#64) 8 ∗
       memRegion (sp + 560#64) 8 ∗
       memRegion (sp + 568#64) 8 ∗
       memRegion (sp + 576#64) 8 ∗
       memRegion (sp + 584#64) 8 ∗
       memRegion (sp + 592#64) 4256 ∗
       memRegion (sp + 4848#64) 8 ∗
       memRegion (sp + 4856#64) 8 ∗
       memRegion (sp + 4864#64) 8 ∗
       memRegion (sp + 4872#64) 232 ∗
       memRegion (sp + 5104#64) 4032 ∗
       memRegion (sp + 9144#64) 8

/-- Permanent tables used by the signer and the routines it calls. -/
def Constants : SepProp :=
      Tables ∗
       ThashVals16.Tab2 ∗
       Zeros ∗
       Fifteens ∗
       Ones ∗
       TreeTyp ∗
       PairLen ∗
       BitLanes ∗
       Shake.Sign16.TypS ∗
       PrfMsg16.ShiftTables ∗
       KTab ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0

set_option maxRecDepth 25000 in
set_option maxHeartbeats 28000000 in
theorem fromPRF (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (p : Spec.Params) (v : Profile p) (P out pm : BitVec 64)
    (sk key pk root rand msg : List (BitVec 8)) (off : Nat)
    (hsk : sk.length = 16) (hkey : key.length = 16) (hpk : pk.length = 16)
    (hroot : root.length = 16) (hrand : rand.length = 16) (hm : 0 < msg.length)
    (hsz : p.sigBytes < 65536) (hb : off+msg.length+3000000 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x215510#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (lr : s.readReg64 .lr = 0x2143e4#64)
    (x0 : s.readReg64 (.gpr 0#5) = (s.sp + 312#64))
    (x1 : s.readReg64 (.gpr 1#5) = pm)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x19 : s.readReg64 (.gpr 19#5) = 0x1244642#64)
    (x21 : s.readReg64 (.gpr 21#5) = pm)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      0 < (fromDigest p (Spec.PRFmsg p key rand msg) (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg) pk sk).length ∧ (fromDigest p (Spec.PRFmsg p key rand msg) (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg) pk sk).length < 65536 →
      (fromDigest p (Spec.PRFmsg p key rand msg) (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg) pk sk).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x215020#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → (calleeSavedVRegs t).2 = (calleeSavedVRegs s).2 →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((fromDigest p (Spec.PRFmsg p key rand msg) (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg) pk sk).length)) ∗
       (newPtr1 pos ↦ₛ (fromDigest p (Spec.PRFmsg p key rand msg) (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg) pk sk)) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Scratch s.sp ∗
       memRegion (s.sp + 312#64) 16 ∗
       memRegion (s.sp + 328#64) 24 ∗
       Work s.sp ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       Shake.Vfy16.PrmR P 16 p.m p.h p.d p.hp p.a p.k ∗
       (pm ↦ₛ msg) ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (0x1244662#64 ↦ₛ pk) ∗
       (0x1244672#64 ↦ₛ root) ∗
       Constants ∗
       HeapAt off ∗
       memRegion out 24 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (callPRF hms hmc s p v (s.sp + 312#64) pm key rand msg off
    hkey hrand hm (by omega) (Scratch s.sp ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Zeros ∗
       Fifteens ∗
       Ones ∗
       TreeTyp ∗
       PairLen ∗
       BitLanes ∗
       Shake.Sign16.TypS ∗
       memRegion out 24 ∗
       (P ↦₆₄ᵣ BitVec.ofNat 64 16) ∗
       ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       memRegion (s.sp + 328#64) 24 ∗
       (0x1244662#64 ↦ₛ pk) ∗
       (0x1244672#64 ↦ₛ root) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗ F)
    target post hpc hrun hal lr x0 x1 x2 ?_)
  · unfold Constants Shake.Vfy16.PrmR
    frame_perm
  intro u hi bh up ur ua us cu
  have ku := Signing.saved cu
  refine Harness.Sha2.Sched.pre_eq ?_ (message hms hmc u p v P out pm (Spec.PRFmsg p key rand msg) pk root msg hi
    hpk hroot (rLength p v key rand msg) hm (by omega) (by omega)
    (Scratch s.sp ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 p.d) ∗
       ((P + 16#64) ↦₃₂ᵣ BitVec.ofNat 32 p.h) ∗
       ((P + 24#64) ↦₃₂ᵣ BitVec.ofNat 32 p.hp) ∗
       ((P + 28#64) ↦₃₂ᵣ BitVec.ofNat 32 p.a) ∗
       ((P + 32#64) ↦₃₂ᵣ BitVec.ofNat 32 p.k) ∗
       Tables ∗
       ThashVals16.Tab2 ∗
       Zeros ∗
       Fifteens ∗
       Ones ∗
       TreeTyp ∗
       PairLen ∗
       BitLanes ∗
       Shake.Sign16.TypS ∗
       memRegion out 24 ∗ (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (P ↦₆₄ᵣ BitVec.ofNat 64 16) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       PrfMsg16.ShiftTables ∗ F) target post up ur ua
    ((ku.1 25#5 (by decide)).trans x25) ((ku.1 22#5 (by decide)).trans x22) ((ku.1 19#5 (by decide)).trans x19) ((ku.1 21#5 (by decide)).trans x21) ((ku.1 20#5 (by decide)).trans x20) ?_)
  · rw [us];frame_perm
  intro w cap lo md bl wp0 wr wa ws w25 w22 kw
  refine Harness.Sha2.Sched.pre_eq ?_ (digestBody hms hmc w p v P out md (Spec.Hmsg p (Spec.PRFmsg p key rand msg) pk root msg)
    (Spec.PRFmsg p key rand msg) pk sk hpk hsk (rLength p v key rand msg)
    (Vfy16.hLength p v _ _ _ _) hsz lo (by omega)
    (((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (0x1244672#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       anyHeap ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (P ↦₆₄ᵣ BitVec.ofNat 64 16) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       PrfMsg16.ShiftTables ∗ F) target post wp0 wr wa w25 w22 ?_)
  · rw [ws,us]
    unfold Scratch
    skip
    frame_perm
  intro t C pos J size c room tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J ∗ ((P + 8#64) ↦₆₄ᵣ BitVec.ofNat 64 p.m) ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 cap) ∗
       (0x1244672#64 ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       anyHeap ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       (0x1244652#64 ↦ₛ key) ∗
       (0x1244682#64 ↦ₛ rand) ∗
       (P ↦₆₄ᵣ BitVec.ofNat 64 16) ∗
       memRegion (newPtr1 off) (hi-off) ∗
       PrfMsg16.ShiftTables) size c room tp tr ta
    (ts.trans (ws.trans us)) (ct.trans (congrArg Prod.snd (kw.trans ku.2.2))))
  frame_perm

end Harness.Sha2.Sign16
