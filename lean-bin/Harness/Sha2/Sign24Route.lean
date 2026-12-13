import Harness.Sha2.Sign24Code
import Harness.Keep
import Harness.Perm
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Sha2.Sign24Xmss
import Harness.Sha2.FBatch24Math
import Harness.Sha2.SchedOk
import Harness.Sha2.Sha256FromL1
import Harness.Shake.Sign24FPush
import Harness.Sha2.ThashVals16Vec2
import Harness.Sha2.Vfy24LayerTail
import Harness.Sha2.Vfy24LayerCall
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Sign24
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.FTree Harness.Sha2.Kg24
open Harness.Shake.Sign24 (VMo VIo vio_full vio_grow vmo_room vio_put vmo_grow vmo_put vmo_empty sub_ofNat' ule23_false)
arm64_proof_prelude

theorem pickLayer (s : State) (L d : Nat) (hL : L < d) (hd : d ≤ 22)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (hpc : s.pc = 0x21c93c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 (BitVec.ofNat 32 L))
    (next : ∀ t : State, t.pc = (if L+1<d then 0x21c94c#64 else 0x21c97c#64) → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (L+1) → KeepRegsV [19#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (((s.sp + 268#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 268#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) post := by
  have hcode := sign24_hasCode
  have h32 : BitVec.setWidth 32 (BitVec.zeroExtend 64 (BitVec.ofNat 32 L)) = BitVec.ofNat 32 L := by bv_omega
  have inc : BitVec.setWidth 64 (BitVec.ofNat 32 L + 1#32) = BitVec.ofNat 64 (L+1) := by
    apply BitVec.eq_of_toNat_eq;simp only [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat];omega
  wp_sym_steps 4
  refine next _ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [wp_norm]
    simp only [BitVec.ule,decide_eq_true_eq,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_ofNat]
    split <;> split <;> first | rfl | omega
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm] <;> bv_omega
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem afterXpk (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c978#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (next : ∀ t : State, t.pc = 0x21ca60#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t F post) :
    SepWP Harness.Text.textProg target s F post := by
  have hcode := sign24_hasCode
  wp_sym_steps 1
  refine next _ rfl ?_ ?_ ?_ ?_
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · refine ⟨fun j hj => ?_, trivial, ?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 32000000 in
theorem nextRoot (hms : MemsetOk) (hmc : MemcpyOk) (s : State)
    (pk sk msg sig : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (hp : Nat) (ptr : BitVec 64)
    (hpk : pk.length = 24) (hmsg : msg.length = 24) (hs : sig.length = 1224+24*hp) (hp0 : 0 < hp) (hh : hp ≤ 9)
    (off : Nat) (hf : off+1800 ≤ 0x1000000) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21c94c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.zeroExtend 64 layer)
    (x27 : s.readReg64 (.gpr 27#5) = BitVec.zeroExtend 64 kp)
    (x21 : s.readReg64 (.gpr 21#5) = tree)
    (x29 : s.readReg64 (.gpr 29#5) = ptr)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 sig.length)
    (next : ∀ (t : State) (off1 : Nat) (J : SepProp), off ≤ off1 → off1 ≤ off+1800 →
      t.pc = 0x21ca60#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp → KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5] s t →
      SepWP Harness.Text.textProg target t
      (Bank s.sp pk sk ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 640#64) ↦ₛ msg) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       ((s.sp + 4976#64) ↦ₛ (Xpk24.root pk layer tree kp sig msg hp)) ∗
       HeapAt off1 ∗
       J ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (Bank s.sp pk sk ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       ((s.sp + 640#64) ↦ₛ msg) ∗
       (ptr ↦ₛ sig) ∗
       memRegion s.sp 4 ∗
       memRegion (s.sp + 4976#64) 24 ∗
       HeapAt off ∗ F) post := by
  have hcode := sign24_hasCode
  simp only [memRegion_four,sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun z0 => ?_
  wp_sym_steps 11
  rw [Bank,splitWork s.sp 10048 (by decide)]
  refine Harness.Sha2.Sched.pre_eq ?_ (Vfy24.call_xpk24 (Xpk24.xpk24_ok hmc hms)
    _ (s.sp + 4976#64) ptr (s.sp + 640#64) (s.sp + 496#64) sig msg pk layer tree kp hp off
    hpk hmsg (by omega) (by omega) hp0 (by omega) (by omega)
    (((s.sp + 392#64) ↦ₛ sk) ∗
       ((s.sp + 144#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 152#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 160#64) ↦₆₄ 0x3830282018100800#64) ∗
       ((s.sp + 168#64) ↦₆₄ 0xffffffffffffffff#64) ∗
       ((s.sp + 176#64) ↦₆₄ 0x0#64) ∗
       ((s.sp + 184#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
       ((s.sp + 192#64) ↦₆₄ 0xfffffffffffffff0#64) ∗
       ((s.sp + 200#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
       ((s.sp + 208#64) ↦₆₄ 0xffffffffffffffe0#64) ∗
       ((s.sp + 216#64) ↦₆₄ 0xffffffffffffffd8#64) ∗
       ((s.sp + 224#64) ↦₆₄ 0xffffffffffffffd0#64) ∗
       ((s.sp + 232#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
       Zeros ∗
       Ones ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 10048) (20480 - 10048) ∗
       ((s.sp + 248#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ F) 0x21c978#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Vfy24.XEnv,RoX,RoW,State.sp_setPC,State.sp_writeReg64,State.sp_setMem,reduceCtorEq,ite_false,BitVec.add_assoc,BitVec.reduceAdd];try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm] <;> bv_omega
  · simp [wp_norm] <;> bv_omega
  · simp [wp_norm]
  · simp [wp_norm,hs]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro u up ur ua us cu off1 low _ high
  have c : CalleeSavedPreserved s u := by simpa only [CalleeSavedPreserved,wp_norm] using cu
  have ss : u.sp = s.sp := by simpa only [wp_norm] using us
  refine afterXpk u _ target post up ur ua ?_
  intro t tp tr ta ts kt
  refine SepWP.weaken_pre ?_ (next t off1 (memRegion (newPtr1 off) (off1-off)) low (by omega)
    tp tr ta (ts.trans ss) ((Signing.saved c).trans kt))
  rw [Bank,splitWork s.sp 10048 (by decide)]
  simp only [Vfy24.XEnv,RoX,RoW,newPtr1,State.sp_setPC,State.sp_writeReg64,State.sp_setMem,reduceCtorEq,ite_false,BitVec.add_assoc,BitVec.reduceAdd]
  refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion s.sp layer) ?_
  exact Entails.of_eq (by frame_perm)

end Harness.Sha2.Sign24
