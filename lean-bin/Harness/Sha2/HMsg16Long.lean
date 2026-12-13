import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Compress
import Harness.Sha2.Kg16Ref
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

theorem inner_ref (r seed root msg : List (BitVec 8)) (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16) (hl : 16 ≤ msg.length) :
    Spec.sha256 (r ++ seed ++ root ++ msg) =
      SF256.sha256From (Spec.SHA256.compress Spec.SHA256.H0 (r ++ seed ++ root ++ msg.take 16)) 64 (msg.drop 16) := by
  have hb : (r ++ seed ++ root ++ msg.take 16).length = 64 := by
    simp only [List.length_append,List.length_take,hr,hs,hk];omega
  rw [← Kg16.sha256_seed _ _ hb,List.append_assoc (r ++ seed ++ root),List.take_append_drop]

set_option maxHeartbeats 12000000 in
theorem long (s : State) (hms : MemsetOk) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8)) (off : Nat)
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16)
    (hl : 16 ≤ msg.length) (hhi : msg.length < 2^32) (hf : off+2048 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x216210#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       KTab ∗
       ((s.sp + 112#64) ↦ₛ Spec.sha256 (r ++ seed ++ root ++ msg)) ∗
       stackFrameAt s.sp 720 ∗
       Buf.spent off 2048 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       KTab ∗
       SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
       memRegion (s.sp + 112#64) 32 ∗
       stackFrameAt s.sp 720 ∗
       HeapAt off ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (compress s hms pr ps pk pm r seed root msg hr hs hk hl hhi
    (SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
     memRegion (s.sp + 112#64) 32 ∗
     stackFrameAt s.sp 720 ∗
     HeapAt off ∗
     F) target post hpc hrun hal x28 x27 x25 x22 x23 ?_)
  · frame_perm
  intro u up ur ua us ul u0 u1 u2 u3 u4 ku
  have hc : (Spec.SHA256.compress Spec.SHA256.H0 (r ++ seed ++ root ++ msg.take 16)).length = 8 := SF256.compress_length _ _
  have cut := Mgf.split_take pm msg 16 hl
  refine Harness.Sha2.Sched.pre_eq ?_ (Buf.call256 (Buf.from256 hms hmc) u (s.sp + 112#64)
    (s.sp + 144#64) (Spec.SHA256.compress Spec.SHA256.H0 (r ++ seed ++ root ++ msg.take 16)) 64 (pm + 16#64) (msg.drop 16) off hc
    (by rw [List.length_drop];omega) hf
    (memRegion (s.sp + 16#64) 64 ∗
     memRegion (s.sp + 176#64) 256 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     (pm ↦ₛ msg.take 16) ∗
     SF256.stateMem true 0x200290#64 Spec.SHA256.H0 ∗
     F)
    0x216210#64 target post up ur ua ul u0 u1 u2 u3 (by rw [List.length_drop,u4]) ?_)
  · rw [us,cut];frame_perm
  intro t tp tr ta ts ct
  have kt : KeepRegsV [19#5, 20#5, 24#5] u t := (KeepRegs.of_calleeSaved (by decide) ct).toV
  refine SepWP.weaken_pre ?_ (next t tp tr ta (ts.trans us) (ku.trans kt))
  rw [us,cut,inner_ref r seed root msg hr hs hk hl]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := s.sp + 144#64)
    (by rw [enc32_length,hc] : (enc32 (Spec.SHA256.compress Spec.SHA256.H0 (r ++ seed ++ root ++ msg.take 16))).length = 32)) ?_
  have hh : SF256.HeapPost off ⊢ Buf.spent off 2048 := by
    refine Entails.sepExists_elim fun hi => Entails.pure_left fun ⟨a,b⟩ => ?_
    exact Buf.mark a (by omega) (by omega)
  refine Mgf.ent1 (by sep_focus) hh ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.HMsg16
