import Harness.Sha2.Fpk32Code
import Harness.Sha2.Fpk32Decode
import Harness.Sha2.Fpk32Enter
import Harness.Sha2.Forest
import Harness.Sha2.Kg32Ref
import Harness.Perm
import Harness.Keep
import Harness.Sha2.Mgf1Sha512Buf
import Harness.Shake.Fpk16Frame
import Harness.Shake.Xmss16Frame
import Harness.Shake.Fpk24Body
import Harness.Shake.Xmss16Node
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk32
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg32 Harness.Adrs Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude


open Harness.Shake.Xmss16 (Saved)

set_option maxHeartbeats 32000000 in
theorem startTrees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 32) (heap : off + 20*d.k+20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224f18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x24 : s.readReg64 (.gpr 24#5) = d.out)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2257ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (dp : BitVec 64) (cap extra top : Nat), Shake.Fpk24.VecOk dp d.k cap off extra top →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 136#64) 8 ∗
       ((s.sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((s.sp + 216#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 220#64) 4 ∗
       ((s.sp + 224#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 228#64) 4 ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       ((s.sp + 240#64) ↦₆₄ dp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 24 ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       ((s.sp + 248#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦₆₄ 4#64) ∗
       ((s.sp + 264#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 272#64) 2216 ∗
       memRegion (s.sp + 2488#64) 140 ∗
       memRegion (s.sp + 2628#64) 140 ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       stackFrameAt s.sp 112 ∗
       (d.mdp ↦ₛ d.md) ∗
       HeapAt off ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 64#64)) (N := 88) (n := 24) (k := 64)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_four (s.sp + 88#64)]
  simp only [sepExists_sepConj_left,sepExists_sepConj_right]
  refine SepWP.exists_elim fun w => ?_
  refine Harness.Sha2.Sched.pre_eq ?_ (decode s d hmc off w g heap
    (memRegion s.sp 24 ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 24 ∗
       memRegion (s.sp + 92#64) 60 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       memRegion (s.sp + 272#64) 2216 ∗
       memRegion (s.sp + 2488#64) 140 ∗
       memRegion (s.sp + 2628#64) 140 ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       F) target post hpc hrun hal x5 x6 x24 x25 x28 ?_)
  · frame_perm
  intro u up ur ua us u25 u28 u24 cu dp cap extra top hvec
  refine SepWP.weaken_pre ?_ (launch u d hms dp g
    ((dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 112 ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       F) target post up ur ua u25 u28 u24 ?_)
  · rw [us,memRegion_split' (b := (s.sp + 64#64)) (N := 88) (n := 24) (k := 64)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 64) (n := 4) (k := 60)
      (b' := (s.sp + 92#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),memRegion_split' (b := (s.sp + 264#64)) (N := 2224) (n := 8) (k := 2216)
      (b' := (s.sp + 272#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 248#64) (BitVec.ofNat 64 cap)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo64_entails_memRegion (s.sp + 264#64) (BitVec.ofNat 64 d.k)) ?_
    refine Mgf.ent1 (by sep_focus) (pointsTo32_entails_memRegion (s.sp + 88#64) (BitVec.ofNat 32 (d.a))) ?_
    exact Entails.of_eq (by frame_perm)
  intro t tp tr ta ts rt ct
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta (ts.trans us) rt (ct.trans cu) dp cap extra top hvec)
  rw [us];frame_perm

theorem allocStack (sp : BitVec 64) :
    stackFrameAt sp 7088 = stackFrameAt sp 96 ∗
      memRegion (sp - 5264#64) 5168 ∗ stackFrameAt (sp - 5264#64) 1824 := by
  rw [show 7088 = 96 + (5168 + 1824) from rfl,
      stackFrameAt_split sp 96 (5168+1824),stackFrameAt_split _ 5168 1824,
      stackFrameAt_eq_memRegion _ 5168]
  rw [show sp - BitVec.ofNat 64 96 - BitVec.ofNat 64 5168 = sp - 5264#64 from by bv_omega]
  <;> try rfl

set_option maxHeartbeats 24000000 in
theorem beginTrees (s : State) (d : Args) (hms : MemsetOk) (hmc : MemcpyOk) (off : Nat)
    (g : Good d 32) (heap : off + 20*d.k+20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x224f18#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x5 : s.readReg64 (.gpr 5#5) = d.mdp)
    (x6 : s.readReg64 (.gpr 6#5) = BitVec.ofNat 64 d.md.length)
    (x24 : s.readReg64 (.gpr 24#5) = d.out)
    (x25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x2257ac#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      Regs t d 0 → calleeSavedVRegs t = calleeSavedVRegs s →
      ∀ (dp : BitVec 64) (cap extra top : Nat), Shake.Fpk24.VecOk dp d.k cap off extra top →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 32 ∗
       ((s.sp + 96#64) ↦₆₄ 0xfffffff800000000#64) ∗
       ((s.sp + 104#64) ↦₆₄ 0xffffffe8fffffff0#64) ∗
       ((s.sp + 112#64) ↦₆₄ (rev64 d.tree >>> 56)) ∗
       ((s.sp + 120#64) ↦₆₄ (rev64 d.tree >>> 48)) ∗
       ((s.sp + 128#64) ↦₆₄ (rev64 d.tree >>> 40)) ∗
       memRegion (s.sp + 136#64) 8 ∗
       ((s.sp + 144#64) ↦₆₄ (rev64 d.tree >>> 32)) ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       ((s.sp + 168#64) ↦₆₄ (rev64 d.tree >>> 24)) ∗
       ((s.sp + 176#64) ↦₆₄ (rev64 d.tree >>> 16)) ∗
       ((s.sp + 184#64) ↦₆₄ (rev64 d.tree >>> 8)) ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       ((s.sp + 208#64) ↦₆₄ BitVec.ofNat 64 (64*d.k)) ∗
       ((s.sp + 216#64) ↦₃₂ d.typ) ∗
       memRegion (s.sp + 220#64) 4 ∗
       ((s.sp + 224#64) ↦₃₂ d.layer) ∗
       memRegion (s.sp + 228#64) 4 ∗
       ((s.sp + 232#64) ↦₆₄ BitVec.ofNat 64 (32*(d.a+1))) ∗
       ((s.sp + 240#64) ↦₆₄ dp) ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion s.sp 16 ∗
       ((s.sp + 16#64) ↦₆₄ d.out) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 248#64) ↦ₛ List.replicate 2240 0#8) ∗
       ((s.sp + 2488#64) ↦ₛ List.replicate 140 0#8) ∗
       ((s.sp + 2628#64) ↦ₛ List.replicate 140 0#8) ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       (dp ↦ₛ Shake.Fpk24.enc d.digits) ∗
       memRegion (dp + BitVec.ofNat 64 (4*d.k)) (4*cap-4*d.k) ∗
       memRegion (0x244638#64 + BitVec.ofNat 64 off) extra ∗
       HeapAt top ∗
       (d.mdp ↦ₛ d.md) ∗
       stackFrameAt s.sp 1824 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion s.sp 24 ∗
       ((s.sp + 24#64) ↦₆₄ d.ctx) ∗
       ((s.sp + 32#64) ↦₆₄ d.ap) ∗
       memRegion (s.sp + 40#64) 4 ∗
       ((s.sp + 44#64) ↦₃₂ BitVec.ofNat 32 (d.k)) ∗
       memRegion (s.sp + 48#64) 8 ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 d.a) ∗
       memRegion (s.sp + 64#64) 88 ∗
       ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 d.k) ∗
       ((s.sp + 160#64) ↦₆₄ BitVec.ofNat 64 (d.a+1)) ∗
       memRegion (s.sp + 168#64) 24 ∗
       ((s.sp + 192#64) ↦₆₄ d.sigp) ∗
       ((s.sp + 200#64) ↦₆₄ BitVec.ofNat 64 d.sig.length) ∗
       memRegion (s.sp + 208#64) 40 ∗
       ((s.sp + 248#64) ↦₆₄ 0#64) ∗
       ((s.sp + 256#64) ↦₆₄ 4#64) ∗
       ((s.sp + 264#64) ↦₆₄ 0#64) ∗
       memRegion (s.sp + 272#64) 2216 ∗
       memRegion (s.sp + 2488#64) 140 ∗
       memRegion (s.sp + 2628#64) 140 ∗
       memRegion (s.sp + 2768#64) 2400 ∗
       stackFrameAt s.sp 1824 ∗
       (d.mdp ↦ₛ d.md) ∗
       HeapAt off ∗
       (d.ap ↦₆₄ d.tree) ∗
       ((d.ap + 8#64) ↦₃₂ d.layer) ∗
       ((d.ap + 12#64) ↦₃₂ d.typ) ∗
       ((d.ap + 16#64) ↦₃₂ d.kp) ∗
       Tables ∗ F) post := by
  have se : stackFrameAt s.sp 1824 = stackFrameAt s.sp 112 ∗ stackFrameAt (s.sp - 112#64) 1712 :=
    stackFrameAt_split _ 112 1712
  rw [se]
  refine Harness.Sha2.Sched.pre_eq ?_ (startTrees s d hms hmc off g heap
    (stackFrameAt (s.sp - 112#64) 1712 ∗ F) target post hpc hrun hal x5 x6 x24 x25 x28 ?_)
  · frame_perm
  intro t tp tr ta ts rt ct dp cap extra top hvec
  refine Harness.Sha2.Sched.pre_eq ?_ (next t tp tr ta ts rt ct dp cap extra top hvec)
  rw [se];frame_perm

end Harness.Sha2.Fpk32
