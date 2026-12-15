import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Prepare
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
import Harness.Shake.VfySpec
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude


open Harness.Sha2.Vfy24 (Profile)
open Harness.Shake.Sign16 (tr32 s64 shr3 and7 md_cinc hd_eq ult_false add7 orr64 sub1 mask_eq mask_not lsl_lsr neg_sh neg_sh')
def signInfo (sp : BitVec 64) (p : Spec.Params) (dg pk sk : List (BitVec 8)) : Info :=
  ⟨(sp + 392#64),(sp + 496#64),(sp + 688#64),BitVec.ofNat 64 (Shake.Vfy16.treeB p dg),
    BitVec.ofNat 32 (Shake.Vfy16.leafB p dg),pk,sk⟩

def fromDigest (p : Spec.Params) (r dg pk sk : List (BitVec 8)) :=
  let T := Spec.digestTree p dg
  let i := Spec.digestLeaf p dg
  let md := dg.take p.mdBytes
  let a := Shake.VfySpec.forsAdrs T i
  let fs := Spec.forsSign p md sk pk a
  let pub := Spec.forsPkFromSig p fs md pk a
  r ++ fs ++ Spec.htSign p pub sk pk T i

theorem tree_lt (p : Spec.Params) (v : Profile p) (dg : List (BitVec 8)) : (Shake.Vfy16.treeB p dg) < 2^64 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) v.valid.tree_le)

theorem inSizes (p : Spec.Params) (v : Profile p) :
    24+24*(p.a+1)*p.k+p.d*(1224+24*p.hp) = p.sigBytes := by
  rw [Shake.VfySpec.sig_eq p v.valid,v.n]
  have x : (1224+24*p.hp) = (p.hp+(2*24+3))*24 := by omega
  rw [x,Nat.mul_assoc,Nat.mul_comm (p.a+1)]

theorem digestAgrees (p : Spec.Params) (v : Profile p) (sp : BitVec 64) (r dg pk sk : List (BitVec 8))
    (hdg : dg.length = p.m) (hpk : pk.length = 24) (hsk : sk.length = 24) :
    (r ++ (signedForest (signInfo sp p dg pk sk) (dg.take p.mdBytes) p.a p.k) ++ (htBytes (signInfo sp p dg pk sk).pk (signInfo sp p dg pk sk).sk (forestPK (signInfo sp p dg pk sk) (dg.take p.mdBytes) p.a p.k) (Shake.Vfy16.treeB p dg) (Shake.Vfy16.leafB p dg) p.hp p.d)) = fromDigest p r dg pk sk := by
  have ht := tree_lt p v dg
  have hi : (Shake.Vfy16.leafB p dg) < 2^p.hp := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hp := v.valid.hp_le
  have h32 := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega : p.hp ≤ 32))
  have hm := v.valid.m_eq
  have m := v.m1
  have len : (dg.take p.mdBytes).length = p.mdBytes := by rw [List.length_take];omega
  have eT : Spec.digestTree p dg = (Shake.Vfy16.treeB p dg) := by
    simp only [Spec.digestTree,Shake.Vfy16.treeB,Shake.Vfy16.hdiv p v.valid]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 v.valid.tree_le)]
  have eL : Spec.digestLeaf p dg = (Shake.Vfy16.leafB p dg) := by
    simp only [Spec.digestLeaf,Shake.Vfy16.leafB,Shake.Vfy16.hdiv p v.valid]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega : p.hp ≤ 64))]
  obtain ⟨sf,rf⟩ := forestAgrees p v.family v.n v.valid v.k (signInfo sp p dg pk sk) ⟨hpk,hsk⟩
    (dg.take p.mdBytes) len (by omega) (Shake.VfySpec.forsAdrs (Shake.Vfy16.treeB p dg) (Shake.Vfy16.leafB p dg))
    rfl (Shake.VfySpec.forsAdrs_tree _ _ ht) rfl (Shake.VfySpec.forsAdrs_keypair _ _ h32)
  rw [htAgrees p v.family v.n v.valid.lgw_eq (signInfo sp p dg pk sk).pk (signInfo sp p dg pk sk).sk _ hpk hsk (pubLength ..) v.valid.d_le hp _ _ ht hi]
  simp only [fromDigest,eT,eL,sf,rf];rfl

set_option maxRecDepth 26000 in
set_option maxHeartbeats 36000000 in
theorem fromIndices (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (p : Spec.Params) (v : Profile p) (P out md : BitVec 64) (dg : List (BitVec 8)) (r pk sk : List (BitVec 8)) (hpk : pk.length = 24) (hsk : sk.length = 24) (hr : r.length = 24)
    (hdg : dg.length = p.m) (hsz : p.sigBytes < 65536)
    (lo : Nat) (hf : lo + 2964000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c01c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (p.h-p.hp))
    (x9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop p.mdBytes).take p.treeBytes) % 2^64)))
    (x11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((Spec.toInt ((dg.drop (p.mdBytes+p.treeBytes)).take p.leafBytes) % 2^64)))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 p.a)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 p.k)
    (x28 : s.readReg64 (.gpr 28#5) = md)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.mdBytes)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 p.hp)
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
       (md ↦ₛ dg) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       HeapAt lo ∗
       memRegion out 24 ∗ F) post := by
  have hv := v.valid
  have hm := hv.m_eq
  have m := v.m1
  have mdL : (dg.take p.mdBytes).length = p.mdBytes := by rw [List.length_take];omega
  refine Harness.Sha2.Sched.pre_eq ?_ (prepareForest hms hmc s p v P out md dg pk hpk
    (memRegion s.sp 8 ∗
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
       (md ↦ₛ dg) ∗
       ((s.sp + 392#64) ↦ₛ sk) ∗
       ((s.sp + 416#64) ↦ₛ r) ∗
       HeapAt lo ∗
       memRegion out 24 ∗ F) target post hpc hrun hal x8 x9 x11 x26 x27 x28 x29 x20 x22 x23 ?_)
  · frame_perm
  intro u pad J up ur ua us u23 u27 u26 u29 u28 u21 ku
  have localAddr : Local (signInfo s.sp p dg pk sk) u.sp := by rw [us];exact ⟨rfl,rfl,rfl⟩
  refine SepWP.weaken_pre ?_ (signCore hms hmc u (signInfo s.sp p dg pk sk) md (dg.take p.mdBytes) p.a p.k lo
    ⟨hpk,hsk⟩ localAddr hv.a_pos hv.a_le v.k hv.k_le (by omega)
    (by rw [mdL,Spec.Params.mdBytes,Nat.mul_comm p.k];exact Nat.le_refl _)
    P out (Shake.Vfy16.treeB p dg) (Shake.Vfy16.leafB p dg) p.hp p.d r hr (tree_lt p v dg) (Nat.mod_lt _ (Nat.two_pow_pos _))
    hv.hp_pos hv.hp_le (Nat.lt_of_lt_of_le (by decide) hv.d_ge) hv.d_le
    (by rw [inSizes p v];exact hsz) hf (((s.sp + 484#64) ↦₃₂ 0#32) ∗
       ((s.sp + 488#64) ↦₆₄ (pad ++ 0#32)) ∗
       Shake.Sign16.TypS ∗
       Kg24.IV ∗
       ((md + BitVec.ofNat 64 p.mdBytes) ↦ₛ dg.drop p.mdBytes) ∗
       J ∗ F)
    target post up ur ua u23 u27 u26 (by rw [mdL];exact u29) u28 u21 ?_)
  · have slice : (md ↦ₛ dg) = ((md ↦ₛ dg.take p.mdBytes) ∗
        ((md + BitVec.ofNat 64 p.mdBytes) ↦ₛ dg.drop p.mdBytes)) := by
      have a := pointsToBytes_append md (dg.take p.mdBytes) (dg.drop p.mdBytes)
      rw [List.take_append_drop,mdL] at a
      exact a
    rw [us,slice,RoX,RoW]
    simp only [signInfo]
    refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 708#64) (0#32)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 712#64) (pad ++ 0#32)) ?_
    refine Entails.of_eq ?_
    rw [memRegion_split' (b := (s.sp + 708#64)) (N := 4268) (n := 4) (k := 4264)
      (b' := (s.sp + 712#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 712#64)) (N := 4264) (n := 8) (k := 4256)
      (b' := (s.sp + 720#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro t C pos J1 size c room tp tr ta ts ct
  have result := digestAgrees p v s.sp r dg pk sk hdg hpk hsk
  rw [result] at size c ⊢
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J1 ∗ ((s.sp + 484#64) ↦₃₂ 0#32) ∗
       ((s.sp + 488#64) ↦₆₄ (pad ++ 0#32)) ∗
       Shake.Sign16.TypS ∗
       Kg24.IV ∗
       ((md + BitVec.ofNat 64 p.mdBytes) ↦ₛ dg.drop p.mdBytes) ∗
       J) size c room tp tr ta
    (ts.trans us) (ct.trans ku))
  frame_perm

end Harness.Sha2.Sign24
