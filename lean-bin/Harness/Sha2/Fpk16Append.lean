import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Capacity
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.RootVec
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.RootVec Harness.Sha2.SkBlocks16
arm64_proof_prelude

set_option maxHeartbeats 22000000 in
theorem copyRoot (s : State) (d : Args) (hmc : MemcpyOk) (i : Nat) (z : Block)
    (g : Good d 16) (hi : i < d.k)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = (if (i+1)=d.k then 0x216bc0#64 else 0x216b8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d (i+1) z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (((z.ptr + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) ∗
       ((s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*(i+1))) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (z.ptr + BitVec.ofNat 64 (16*i)) 16 ∗
       ((s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) ∗
       ((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ F) post := by
  have hcode := fpk16_hasCode
  have hk := g.km
  obtain ⟨x19, x20, x28, x21⟩ := r
  wp_sym_steps 4
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memcpy16 hmc _ (z.ptr + BitVec.ofNat 64 (16*i)) (s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) (node d i) (node_length d i)
    (((s.sp + 3640#64) ↦₆₄ BitVec.ofNat 64 (16*i)) ∗ F) 0x216bac#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu _
  have uS : u.sp = s.sp := by simp only [wp_norm,us]
  have u19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (16*i) := by simp only [wp_norm, cu.1, x19]
  have u20 : u.readReg64 (.gpr 20#5) = (s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) := by simp only [wp_norm, cu.2.1, x20]
  have u28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d.k-i) := by simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.1, x28]
  have u21 : u.readReg64 (.gpr 21#5) = z.ptr := by simp only [wp_norm, cu.2.2.1, x21]
  have plus : BitVec.ofNat 64 (16*i) + 16#64 = BitVec.ofNat 64 (16*(i+1)) := by
    rw [Nat.mul_add 16 i 1,Nat.mul_one,BitVec.ofNat_add]
  have dec : BitVec.ofNat 64 (d.k-i) - 1#64 = BitVec.ofNat 64 (d.k-(i+1)) := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_sub,BitVec.toNat_ofNat];omega
  have test : BitVec.ofNat 64 (d.k-i) = 1#64 ↔ i+1=d.k := by
    simp only [← BitVec.toNat_inj,BitVec.toNat_ofNat];omega
  wp_sym_steps 5
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm,test]
  · simp [wp_norm,ur]
  · unfold State.spAligned at *;simpa [wp_norm] using ua
  · simp [wp_norm,uS]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm,uS,plus,u21,BitVec.add_assoc] <;> try rfl
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) cu).2.2

set_option maxHeartbeats 16000000 in
theorem appendRoot (s : State) (d : Args) (hmc : MemcpyOk) (start i : Nat) (z : Block)
    (g : Good d 16) (hi : i < d.k) (ok : RootVec.Ok start 16 (16*i+16) z) (budget : start + 4*(16*d.k) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216b9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (r : Writing s d i z)
    (next : ∀ t : State, t.pc = (if (i+1)=d.k then 0x216bc0#64 else 0x216b8c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Writing t d (i+1) z → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (Packed s.sp d start (i+1) z ∗
       ((s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Packed s.sp d start i z ∗
       ((s.sp + 3064#64 + BitVec.ofNat 64 (16*i)) ↦ₛ node d i) ∗ F) post := by
  have hc := ok.cap
  have hr := ok.room
  have range : z.cap ≤ 0x1000000 := by omega
  simp only [Packed,live,area] at next ⊢
  rw [slack _ _ _ 16 hr range]
  refine Harness.Sha2.Sched.pre_eq ?_ (copyRoot s d hmc i z g hi
    (header (s.sp + 3624#64) z ∗
       (z.ptr ↦ₛ roots d i) ∗
       memRegion (z.ptr + BitVec.ofNat 64 (16*i+16)) (z.cap-(16*i+16)) ∗
       memRegion (newPtr1 start) (z.base-start) ∗
       HeapAt z.top ∗
       stackFrameAt s.sp 112 ∗
       F) target post hpc hrun hal r ?_)
  · ac_rfl
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct)
  rw [storeRoot,show 16*(i+1) = 16*i+16 by omega]
  ac_rfl

end Harness.Sha2.Fpk16
