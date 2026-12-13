import Harness.Sha2.Sign16Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign16Sibling
import Harness.Sha2.FBatch16Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign16FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Fors16Ok
import Harness.Shake.Sign16FIdx
import Harness.Shake.Fpk16Frame
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg16 Harness.Sha2.FTree Harness.Sha2.Kg16
open Harness.Shake.Sign16 (xr_val idx_lt div_xor_lt)
open Harness.Shake.Fpk16 (tr64 add32_val lsl_val add_ult swN)
open Harness.Shake.Sign16 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule15_false)
arm64_proof_prelude

def path (d : Info) (i dig a count : Nat) : List (BitVec 8) :=
  (List.range count).flatMap fun j => FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))

theorem path_succ (d : Info) (i dig a j : Nat) :
    path d i dig a (j+1) = path d i dig a j ++ FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1)) := by
  simp only [path,List.range_succ,List.flatMap_append,List.flatMap_singleton]

theorem path_len (d : Info) (i dig a j : Nat) : (path d i dig a j).length = 16*j := by
  apply flat_length
  exact fun _ => FBatch16.node_len ..

theorem advance (s : State) (a j len : Nat) (ha : a ≤ 14) (hj : j < a)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21542c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 j)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-j))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (next : ∀ t : State, t.pc = (if j+1 = a then 0x215440#64 else 0x2153d4#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j+1) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-(j+1)) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (len+16) → KeepRegsV [19#5, 21#5, 22#5, 26#5, 27#5, 28#5, 29#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 (len+16)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 len) ∗ F) post := by
  have hcode := sign16_hasCode
  have jb : BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := tr64 _
  have rb : BitVec.setWidth 32 (BitVec.ofNat 64 (a-j)) = BitVec.ofNat 32 (a-j) := tr64 _
  have dec : BitVec.setWidth 64 (BitVec.ofNat 32 (a-j) - 1#32) = BitVec.ofNat 64 (a-(j+1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth,BitVec.toNat_sub,BitVec.toNat_ofNat];omega
  have inc : BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) = BitVec.ofNat 64 (j+1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have step : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len+16) := (BitVec.ofNat_add ..).symm
  have test : (BitVec.ofNat 32 (a-j) != 1#32) = !decide (j+1=a) := by
    by_cases e : j+1=a
    · rw [show a-j=1 by omega,decide_eq_true e];rfl
    simp only [e,decide_false,Bool.not_false,bne_iff_ne,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat]
    omega
  wp_sym_steps 5
  rw [step]
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases h : j+1=a <;> simp [h]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm]
  · simp only [wp_norm]
  · simp only [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 24000000 in
theorem authStep (hms : MemsetOk) (hmc : MemcpyOk) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)) (hv : VIo off0 cap data.length off ptr)
    (hf : off0 + 4*(data.length+16) ≤ 0x1000000)
    (d : Info) (i dig a : Nat) (j : Nat) (g : Valid d 16) (hA : a ≤ 14) (hD : dig < 2^a) (f : Fits i a) (hj : j < a) (loc : Local d s.sp)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2153d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 i)
    (x29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 dig)
    (x23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 j)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-j))
    (x20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 data.length)
    (next : ∀ (t : State) (cap1 : Nat) (ptr1 : BitVec 64) (off1 : Nat),
      VIo off0 cap1 (data.length+16) off1 ptr1 → t.pc = (if j+1 = a then 0x215440#64 else 0x2153d4#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (j+1) →
      t.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (a-(j+1)) →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (data.length+16) →
      t.readReg64 (.gpr 24#5) = ptr1 → KeepRegsV [19#5, 21#5, 22#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))) ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 (data.length+16)) ∗
       Env d ∗
       Work s.sp ∗
       memRegion (s.sp + 4848#64) 16 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 536#64) off0 cap ptr off data ∗
       ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       Env d ∗
       Work s.sp ∗
       memRegion (s.sp + 4848#64) 16 ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq ?_ (sibling hms hmc s d i dig a j g hA hD f hj loc
    (VMo (s.sp + 536#64) off0 cap ptr off data ∗ ((s.sp + 552#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ F) target post hpc hrun hal x22 x29 x23 x25 ?_)
  · frame_perm
  intro u up ur ua us ku
  rw [splitWork s.sp 112 (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (appendNode hmc u ptr off0 cap off data hv hf (FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1)))
    (FBatch16.node_len ..) (Env d ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗ F) target post up ur ua ((ku.1 20#5 (by decide)).trans x20) ?_)
  · rw [us];frame_perm
  intro v cap1 ptr1 off1 hv1 vp vr va vs vl vm kv
  refine Harness.Sha2.Sched.pre_eq ?_ (advance v a j data.length hA hj
    (VMo (s.sp + 536#64) off0 cap1 ptr1 off1 (data ++ FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))) ∗
       stackFrameAt s.sp 112 ∗
       Env d ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 112) (20480 - 112) ∗
       ((s.sp + 4848#64) ↦ₛ FBatch16.node d j (i*2^(a-j)+(dig/2^j ^^^ 1))) ∗ F) target post vp vr va (((kv.1 23#5 (by decide)).trans (ku.1 23#5 (by decide))).trans x23) (((kv.1 25#5 (by decide)).trans (ku.1 25#5 (by decide))).trans x25) vl ?_)
  · rw [vs,us];frame_perm
  intro t tp tr ta ts tj tb tl kt
  refine SepWP.weaken_pre ?_ (next t cap1 ptr1 off1 hv1 tp tr ta (ts.trans (vs.trans us)) tj tb tl
    ((kt.1 24#5 (by decide)).trans vm)
    (((KeepRegsV.mono (by decide) ku).trans (KeepRegsV.mono (by decide) kv)).trans
      (KeepRegsV.mono (by decide) kt)))
  rw [vs,us,splitWork s.sp 112 (by decide)]
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := (s.sp + 4848#64))
    (FBatch16.node_len d j (i*2^(a-j)+(dig/2^j ^^^ 1)))) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign16
