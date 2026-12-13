import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Result
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.SignRegs
import Harness.Shake.Sign16Epi
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

set_option maxRecDepth 24000 in
set_option maxHeartbeats 24000000 in
theorem signTail (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (P out fp : BitVec 64) (pk sk msg r fs : List (BitVec 8)) (T i hp d : Nat)
    (hT : T < 2^64) (hi : i < 2^hp) (hp0 : 0 < hp) (hh : hp ≤ 9) (hd0 : 0 < d) (hd : d ≤ 22) (hpk : pk.length = 16) (hsk : sk.length = 16) (hmsg : msg.length = 16) (hr : r.length = 16) (hfs : 16 ≤ fs.length)
    (bound : 16+fs.length+d*(560+16*hp) < 65536)
    (lo : Nat) (hf : lo+2884000 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x214540#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 T)
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 hp)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs.length)
    (x19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 i)
    (x22 : s.readReg64 (.gpr 22#5) = out)
    (x24 : s.readReg64 (.gpr 24#5) = fp)
    (x25 : s.readReg64 (.gpr 25#5) = P)
    (next : ∀ (t : State) (C pos : Nat) (J0 : SepProp),
      0 < (r ++ fs ++ (htBytes pk sk msg T i hp d)).length ∧ (r ++ fs ++ (htBytes pk sk msg T i hp d)).length < 65536 →
      (r ++ fs ++ (htBytes pk sk msg T i hp d)).length ≤ C → pos+C ≤ 0x1000000 →
      t.pc = 0x215020#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      ((out ↦₆₄ BitVec.ofNat 64 C) ∗
       ((out + 8#64) ↦₆₄ newPtr1 pos) ∗
       ((out + 16#64) ↦₆₄ BitVec.ofNat 64 ((r ++ fs ++ (htBytes pk sk msg T i hp d)).length)) ∗
       (newPtr1 pos ↦ₛ (r ++ fs ++ (htBytes pk sk msg T i hp d))) ∗
       J0 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 4 ∗
       memRegion (s.sp + 40#64) 8 ∗
       ((s.sp + 48#64) ↦₆₄ ~~~(BitVec.ofNat 64 (2^hp-1))) ∗
       memRegion (s.sp + 72#64) 8 ∗
       memRegion (s.sp + 80#64) 8 ∗
       memRegion (s.sp + 88#64) 8 ∗
       memRegion (s.sp + 96#64) 8 ∗
       memRegion (s.sp + 104#64) 8 ∗
       memRegion (s.sp + 112#64) 8 ∗
       memRegion (s.sp + 120#64) 8 ∗
       memRegion (s.sp + 128#64) 8 ∗
       memRegion (s.sp + 136#64) 8 ∗
       memRegion (s.sp + 144#64) 8 ∗
       memRegion (s.sp + 152#64) 8 ∗
       memRegion (s.sp + 160#64) 8 ∗
       memRegion (s.sp + 168#64) 8 ∗
       memRegion (s.sp + 176#64) 8 ∗
       memRegion (s.sp + 184#64) 8 ∗
       memRegion (s.sp + 200#64) 8 ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 216#64) 8 ∗
       memRegion (s.sp + 224#64) 8 ∗
       memRegion (s.sp + 232#64) 8 ∗
       memRegion (s.sp + 240#64) 8 ∗
       memRegion (s.sp + 248#64) 8 ∗
       memRegion (s.sp + 256#64) 8 ∗
       memRegion (s.sp + 264#64) 8 ∗
       memRegion (s.sp + 272#64) 8 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 496#64) 8 ∗
       memRegion (s.sp + 504#64) 8 ∗
       memRegion (s.sp + 512#64) 8 ∗
       ((s.sp + 520#64) ↦ₛ msg) ∗
       memRegion (s.sp + 536#64) 24 ∗
       memRegion (s.sp + 560#64) 4288 ∗
       memRegion (s.sp + 4848#64) 4288 ∗
       memRegion (s.sp + 9144#64) 4 ∗
       ((P + 20#64) ↦₃₂ᵣ BitVec.ofNat 32 d) ∗
       BitLanes ∗
       ((s.sp + 296#64) ↦ₛ sk) ∗
       ((s.sp + 448#64) ↦ₛ enc32 (seedSt pk)) ∗
       RoX ∗
       Work s.sp ∗
       HeapAt lo ∗
       ((s.sp + 312#64) ↦ₛ r) ∗
       (fp ↦ₛ fs) ∗
       memRegion out 24 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (completeTree hms hmc s P out fp fs.length T i hp d pk sk msg
    hpk hsk hmsg hT hi hp0 hh hd0 hd lo (by omega) (((s.sp + 312#64) ↦ₛ r) ∗
       (fp ↦ₛ fs) ∗
       memRegion out 24 ∗ F)
    target post hpc hrun hal x21 x20 x23 x19 x22 x24 x25 ?_)
  · frame_perm
  intro u ptr off J low high hl up ur ua us u23 u28 u29 u24 u22 cu
  have htpos : 0 < (htBytes pk sk msg T i hp d).length := by rw [hl];exact Nat.mul_pos hd0 (by omega)
  have hsz : 0 < (r ++ fs ++ (htBytes pk sk msg T i hp d)).length ∧ (r ++ fs ++ (htBytes pk sk msg T i hp d)).length < 65536 := by
    rw [List.length_append,List.length_append,hr,hl];exact ⟨by omega,bound⟩
  refine Harness.Sha2.Sched.pre_eq ?_ (assemble hmc u out r fs (htBytes pk sk msg T i hp d) fp ptr hr hfs htpos
    hsz.2 off (by omega) (J ∗ F) target post up ur ua u23 u28 u29 u24 u22 ?_)
  · rw [us];frame_perm
  intro t C pos J0 c c0 tp tr ta ts ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t C pos (J0 ∗ J) hsz c c0 tp tr ta (ts.trans us) (ct.trans cu))
  rw [sepConj_assoc J0]

end Harness.Sha2.Sign16
