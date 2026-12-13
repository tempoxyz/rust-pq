import Harness.Sha2.HMsg32Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg32Pack
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg32
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem assemble (s : State) (hmc : MemcpyOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8))
    (hr : r.length = 32) (hs : seed.length = 32) (hk : root.length = 32) (hL : 32 ≤ msg.length)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224248#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x27 : s.readReg64 (.gpr 27#5) = pr)
    (x26 : s.readReg64 (.gpr 26#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x2243a4#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →

      KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 112#64) ↦ₛ (r ++ seed ++ root ++ msg.take 32)) ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 112#64) 128 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗ F) post := by
  have ht : (msg.take 32).length = 32 := by rw [List.length_take,Nat.min_eq_left hL]
  have hk1 : (r ++ seed).length = 64 := by rw [List.length_append,hr,hs]
  have hk2 : (r ++ seed ++ root).length = 96 := by rw [List.length_append,hk1,hk]
  refine Harness.Sha2.Sched.pre_eq ?_ (first s pr ps r hr
    ((ps ↦ₛ seed) ∗
     (pk ↦ₛ root) ∗
     (pm ↦ₛ msg) ∗
     memRegion (s.sp + 144#64) 32 ∗
     memRegion (s.sp + 176#64) 32 ∗
     memRegion (s.sp + 208#64) 32 ∗
     F)
    target post hpc hrun hal x27 x26 ?_)
  · rw [memRegion_split' (b := (s.sp + 112#64)) (N := 128) (n := 32) (k := 96)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 96) (n := 32) (k := 64)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 64) (n := 32) (k := 32)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    frame_perm
  intro a ap ar aa as' al a0 a1 a2 a27 ka
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc a (s.sp + 144#64) ps seed 32 hs
    (by decide) _ 0x224384#64 target post ap ar aa al a0 a1 a2 ?_)
  intro b bp br ba bs cb _
  have b27 := cb.2.2.2.2.2.2.2.2.1.trans a27
  have b25 := cb.2.2.2.2.2.2.1.trans ((ka.1 25#5 (by decide)).trans x25)
  have bs0 := bs.trans as'
  have hcode := hMsg32_hasCode
  wp_sym_steps 4
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (s.sp + 176#64) pk root 32 hk (by omega)
    _ 0x224394#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,br]
  · unfold State.spAligned at *; simpa [wp_norm] using ba
  · simp [wp_norm]
  · simp [wp_norm,b27]
  · simp [wp_norm]
  · simp [wp_norm]
  intro c cp cr ca xcs cc _
  have cs : c.sp = s.sp := by simp only [wp_norm, xcs, bs0]

  have c27 : c.readReg64 (.gpr 27#5) = (s.sp + 112#64) := by simp only [wp_norm, cc.2.2.2.2.2.2.2.2.1, b27]
  have c23 : c.readReg64 (.gpr 23#5) = pm := by
    simp only [cc.2.2.2.2.1,wp_norm,cb.2.2.2.2.1]
    exact ((ka.1 23#5 (by decide)).trans x23)
  rw [Mgf.split_take pm msg 32 hL]
  wp_sym_steps 4
  refine Mgf.pf (Mgf.f2 (by sep_focus)) (SF.call_memcpy_n hmc _ (s.sp + 208#64) pm (msg.take 32) 32 ht (by omega)
    _ 0x2243a4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,cr]
  · unfold State.spAligned at *; simpa [wp_norm] using ca
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta xts ct _
  have ts : t.sp = s.sp := by simp only [wp_norm, xts, cs]

  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts ?_)
  · rw [pointsToBytes_append,List.length_append,hk1,hk,
      pointsToBytes_append,hk1,pointsToBytes_append,hr,Mgf.split_take pm msg 32 hL]
    simp only [Nat.reduceAdd,BitVec.add_assoc s.sp,BitVec.reduceAdd];frame_perm
  · refine (KeepRegsV.mono (rs' := [19#5, 20#5, 22#5, 23#5, 24#5]) (by decide) ka).trans ?_
    · refine ⟨fun r h => ?_,trivial,?_⟩
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl
        · simp only [wp_norm, ct.1, cc.1, cb.1]
        · simp only [wp_norm, ct.2.1, cc.2.1, cb.2.1]
        · simp only [wp_norm, ct.2.2.2.1, cc.2.2.2.1, cb.2.2.2.1]
        · simp only [wp_norm, ct.2.2.2.2.1, cc.2.2.2.2.1, cb.2.2.2.2.1]
        · simp only [wp_norm, ct.2.2.2.2.2.1, cc.2.2.2.2.2.1, cb.2.2.2.2.2.1]
      · simp only [wp_norm, ct.2.2.2.2.2.2.2.2.2.2.2, cc.2.2.2.2.2.2.2.2.2.2.2, cb.2.2.2.2.2.2.2.2.2.2.2]

end Harness.Sha2.HMsg32
