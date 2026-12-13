import Harness.Sha2.HMsg16Code
import Harness.Sha2.Arena
import Harness.Sha2.Mgf1Sha512Ok
import Harness.Perm
import Harness.Keep
import Harness.Alloc.DoReserve1
import Harness.Sha2.HMsg16Feed
import Harness.Sha2.HMsg16Arrange
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.HMsg16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Alloc KeccakBin.Round
arm64_proof_prelude

set_option maxHeartbeats 12000000 in
theorem compress (s : State) (hms : MemsetOk) (pr ps pk pm : BitVec 64) (r seed root msg : List (BitVec 8))
    (hr : r.length = 16) (hs : seed.length = 16) (hk : root.length = 16) (hL : 16 ≤ msg.length) (hhi : msg.length < 2^32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x215dcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x28 : s.readReg64 (.gpr 28#5) = pr)
    (x27 : s.readReg64 (.gpr 27#5) = ps)
    (x25 : s.readReg64 (.gpr 25#5) = pk)
    (x22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 msg.length)
    (x23 : s.readReg64 (.gpr 23#5) = pm)
    (next : ∀ t : State, t.pc = 0x21a194#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 .lr = 0x216210#64 →
      t.readReg64 (.gpr 0#5) = (s.sp + 112#64) →
      t.readReg64 (.gpr 1#5) = (s.sp + 144#64) →
      t.readReg64 (.gpr 2#5) = 64#64 →
      t.readReg64 (.gpr 3#5) = (pm + 16#64) →
      t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (msg.length-16) →
      KeepRegsV [19#5, 20#5, 24#5] s t →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 16#64) 64 ∗
       ((s.sp + 144#64) ↦ₛ enc32 (Spec.SHA256.compress Spec.SHA256.H0 (r ++ seed ++ root ++ msg.take 16))) ∗
       memRegion (s.sp + 176#64) 256 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       KTab ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 16#64) 64 ∗
       memRegion (s.sp + 144#64) 32 ∗
       memRegion (s.sp + 176#64) 256 ∗
       (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
       KTab ∗ F) post := by
  have hcode := hMsg16_hasCode
  rw [memRegion_split' (b := (s.sp + 176#64)) (N := 256) (n := 64) (k := 192)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  wp_sym_steps 6
  refine Mgf.pf (by sep_focus) (call_memset hms _ (s.sp + 240#64) 0#8 192 (by decide)
    _ 0x215de4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua xus cu _
  have us : u.sp = s.sp := by simp only [wp_norm, xus]

  have ku : KeepRegsV [19#5, 20#5, 22#5, 23#5, 24#5] s u := by
    refine ⟨fun r h => ?_,trivial,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · simp only [wp_norm, cu.1]
      · simp only [wp_norm, cu.2.1]
      · simp only [wp_norm, cu.2.2.2.1]
      · simp only [wp_norm, cu.2.2.2.2.1]
      · simp only [wp_norm, cu.2.2.2.2.2.1]
    · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.2.2]
  have h26 : u.readReg64 (.gpr 26#5) = u.sp + 240#64 := by
    rw [us];simp only [wp_norm, cu.2.2.2.2.2.2.2.1]
  have cut := Mgf.split_take pm msg 16 hL
  rw [cut]
  have ht : (msg.take 16).length = 16 := by rw [List.length_take,Nat.min_eq_left hL]
  refine Harness.Sha2.Sched.pre_eq ?_ (arrange u pr ps pk pm r seed root (msg.take 16)
    hr hs hk ht (memRegion (s.sp + 144#64) 32 ∗
     KTab ∗
     ((pm + 16#64) ↦ₛ msg.drop 16) ∗
     F)
    target post up ur ua ?_ ?_ ?_ ?_ h26 ?_)
  · rw [us];frame_perm
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.2.1, x28]
  · simp only [wp_norm, cu.2.2.2.2.2.2.2.2.1, x27]
  · simp only [wp_norm, cu.2.2.2.2.2.2.1, x25]
  · simp only [wp_norm, cu.2.2.2.2.1, x23]
  intro a ap ar aa asp a26 a8 ka
  refine Harness.Sha2.Sched.pre_eq ?_ (compute a (r ++ seed ++ root ++ msg.take 16)
    (memRegion (s.sp + 16#64) 64 ∗
     memRegion (s.sp + 144#64) 32 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
     F)
    target post ap ar aa (by rw [asp];exact a26) a8 ?_)
  · rw [asp,us,cut];frame_perm
  intro b v bp br ba bsp hv rb cb h6 h2 kb
  have k := (ku.trans ka).trans kb
  refine Harness.Sha2.Sched.pre_eq ?_ (feed b pm msg.length (r ++ seed ++ root ++ msg.take 16) v hv hL hhi cb rb
    (memRegion (s.sp + 16#64) 64 ∗
     memRegion (s.sp + 176#64) 256 ∗
     (pr ↦ₛ r) ∗
       (ps ↦ₛ seed) ∗
       (pk ↦ₛ root) ∗
       (pm ↦ₛ msg) ∗
     KTab ∗
     F)
    target post bp br ba ((k.1 22#5 (by decide)).trans x22) ((k.1 23#5 (by decide)).trans x23) h6 h2 ?_)
  · rw [bsp,asp,us];frame_perm
  intro t tp tr ta ts tl t0 t1 t2 t3 t4 kt
  have sp := bsp.trans (asp.trans us)
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans sp) tl
    (by rw [← sp];exact t0) (by rw [← sp];exact t1) t2 t3 t4 ((KeepRegsV.mono (rs' := [19#5, 20#5, 24#5]) (by decide) k).trans kt))
  rw [sp];frame_perm

end Harness.Sha2.HMsg16
