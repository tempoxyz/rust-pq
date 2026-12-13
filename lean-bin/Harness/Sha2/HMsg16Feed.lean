import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Init
import Harness.Sha2.Sha256FromOk
import Harness.Sha2.Sha256FromL1
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem feed (s : State) (pm : BitVec 64) (len : Nat) (blk : List (BitVec 8)) (v : Spec.SHA256.State)
    (hv : v = rounds (Spec.SHA256.schedule blk) st0 64) (hl : 16 ≤ len) (hb : len < 2^32) (hc : HC s) (hw : RegsC s v)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2161c8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 len)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 v.2.1)
    (x2 : s.readReg64 (.gpr 2#5) = BitVec.setWidth 64 v.2.2.2.2.2.1)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x216210#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 112#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = (pm + 16#64) →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (len-16) →
      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 144#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 blk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 144#64) 32 ∗ F) post := by
  have hcode := hMsg16_hasCode
  obtain ⟨x7, x5, x1, x0, x26, x25, x17, x18⟩ := hw
  obtain ⟨x16,x12,x15,x10,x11,x8,x13,x9⟩ := hc
  rw [memRegion_split' (b := (s.sp + 144#64)) (N := 32) (n := 4) (k := 28)
      (b' := (s.sp + 148#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 148#64)) (N := 28) (n := 4) (k := 24)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 24) (n := 4) (k := 20)
      (b' := (s.sp + 156#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 156#64)) (N := 20) (n := 4) (k := 16)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 16) (n := 4) (k := 12)
      (b' := (s.sp + 164#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 164#64)) (N := 12) (n := 4) (k := 8)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 8) (n := 4) (k := 4)
      (b' := (s.sp + 172#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_four,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z0 => ?_
  refine SepWP.exists_elim fun z1 => ?_
  refine SepWP.exists_elim fun z2 => ?_
  refine SepWP.exists_elim fun z3 => ?_
  refine SepWP.exists_elim fun z4 => ?_
  refine SepWP.exists_elim fun z5 => ?_
  refine SepWP.exists_elim fun z6 => ?_
  refine SepWP.exists_elim fun z7 => ?_
  wp_sym_steps 18
  refine Harness.Sha2.Sched.pre_eq ?_ (next _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [show Spec.SHA256.H0 = [0x6a09e667#32, 0xbb67ae85#32, 0x3c6ef372#32, 0xa54ff53a#32, 0x510e527f#32, 0x9b05688c#32, 0x1f83d9ab#32, 0x5be0cd19#32] from rfl,
      SF256.compress_eq _ _ _ _ _ _ _ _ _ v hv.symm, SF256.enc32_cells8]
    simp only [wp_norm,hv,st0]
    try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm];bv_omega
  · exact ⟨by intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp [wp_norm], trivial, by simp [wp_norm]⟩

end Harness.Sha2.HMsg16
