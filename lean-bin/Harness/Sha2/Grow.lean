/- Capacity doubling in the H_msg and MGF1 vector builders. Since the
bump allocator does not free the old vector, retain its entire region. -/
import Harness.Sha2.Arena
import Harness.Perm
open Arm64 ProofLib Harness.Alloc Harness.MemOps

namespace Harness.Sha2.Buf

arm64_proof_prelude

theorem f4 {P A B C D F : SepProp} (h : P = (A ∗ B ∗ C ∗ D) ∗ F) :
    P = A ∗ B ∗ C ∗ D ∗ F := by rw [h]; simp only [sepConj_assoc]

theorem f5 {P A B C D E F : SepProp} (h : P = (A ∗ B ∗ C ∗ D ∗ E) ∗ F) :
    P = A ∗ B ∗ C ∗ D ∗ E ∗ F := by rw [h]; simp only [sepConj_assoc]

theorem double (hmc : MemcpyOk) (s : State) (v p : BitVec 64)
    (data : List (BitVec 8)) (cap len add off : Nat) (hd : data.length = len)
    (h8 : 8 ≤ cap) (hle : len ≤ cap) (hfit : len+add ≤ 2*cap)
    (hf : off+2*cap ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hp : s.pc = 0x21687c#64) (hr : s.status = .Running) (ha : s.spAligned = true)
    (lr : s.readReg64 .lr = ret) (x0 : s.readReg64 .x0 = v)
    (x1 : s.readReg64 .x1 = BitVec.ofNat 64 len) (x2 : s.readReg64 .x2 = BitVec.ofNat 64 add)
    (x3 : s.readReg64 .x3 = 1#64) (x4 : s.readReg64 .x4 = 1#64)
    (next : ∀ t : State, t.pc = ret → t.status = .Running → t.spAligned = true →
      t.sp = s.sp → CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
        ((v ↦₆₄ BitVec.ofNat 64 (2*cap)) ∗ ((v + 8#64) ↦₆₄ newPtr1 off) ∗
         (newPtr1 off ↦ₛ data) ∗ memRegion (newPtr1 off + BitVec.ofNat 64 len) (2*cap-len) ∗
         memRegion p cap ∗ HeapAt (off+2*cap) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s ((v ↦₆₄ BitVec.ofNat 64 cap) ∗ ((v + 8#64) ↦₆₄ p) ∗
      (p ↦ₛ data) ∗ memRegion (p + BitVec.ofNat 64 len) (cap-len) ∗ HeapAt off ∗
      stackFrameAt s.sp 112 ∗ F) post := by
  have eq : rnc1 len add cap = 2*cap := by unfold rnc1;split <;> split <;> omega
  refine SepWP.memRegion_bytes (p + BitVec.ofNat 64 len) (cap-len)
    (by omega) (by sep_focus) fun slack hs => ?_
  have hc : (data ++ slack).length = cap := by rw [List.length_append,hd,hs];omega
  refine Sched.pre_eq ?_ (call_dr1 (dr1_ok hmc) s v p cap len add off (data ++ slack) hc
    (by omega) (by omega) (by omega) (by omega) F ret target post hp hr ha lr x0 x1 x2 x3 x4 ?_)
  · rw [pointsToBytes_append,hd];frame_perm
  intro t tp tr ta ts ct
  simp only [eq,Nat.sub_self,memRegion_zero,emp_sepConj]
  refine SepWP.weaken_pre ?_ (next t tp tr ta ts ct)
  refine Mgf.ent1 (by sep_focus) (pointsToBytes_entails_memRegion_of_length (a := p) hc) ?_
  rw [pointsToBytes_append,hd]
  refine Mgf.ent1 (by sep_focus)
    (pointsToBytes_entails_memRegion_of_length (a := newPtr1 off + BitVec.ofNat 64 len) hs) ?_
  have b := memRegion_split_le (newPtr1 off + BitVec.ofNat 64 len)
    (cap-len) (2*cap-len) (by omega) (by omega)
  rw [BitVec.add_assoc (newPtr1 off) (BitVec.ofNat 64 len) _, ← BitVec.ofNat_add len _, Nat.add_sub_of_le hle,
    show 2*cap-len-(cap-len) = 2*cap-cap by omega] at b
  rw [b]
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Buf
