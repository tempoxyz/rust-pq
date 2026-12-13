import Harness.Sha2.Fpk16Code
import Harness.Sha2.Fpk16Moves
import Harness.Sha2.Forest
import Harness.Sha2.Kg16Ref
import Harness.Perm
import Harness.Keep
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Fpk16
open KeccakBin KeccakBin.Round Harness.Alloc Harness.Sha2.Forest Harness.Sha2.Kg16 Harness.Adrs Harness.Sha2.Sched
arm64_proof_prelude

/-- Stack addresses shared between the leaf gather and the path gathers. -/
def Staged (sp : BitVec 64) : SepProp :=
  ((sp + 16#64) ↦₆₄ (sp + 3592#64)) ∗
       ((sp + 24#64) ↦₆₄ (sp + 3576#64)) ∗
       ((sp + 32#64) ↦₆₄ (sp + 3560#64)) ∗
       ((sp + 40#64) ↦₆₄ (sp + 3544#64)) ∗
       ((sp + 48#64) ↦₆₄ (sp + 3528#64)) ∗
       ((sp + 56#64) ↦₆₄ (sp + 3512#64)) ∗
       ((sp + 64#64) ↦₆₄ (sp + 3608#64)) ∗
       ((sp + 72#64) ↦₆₄ (sp + 3496#64)) ∗
       ((sp + 80#64) ↦₆₄ (sp + 3480#64)) ∗
       ((sp + 88#64) ↦₆₄ (sp + 3464#64)) ∗
       ((sp + 96#64) ↦₆₄ (sp + 3448#64)) ∗
       ((sp + 104#64) ↦₆₄ (sp + 3432#64)) ∗
       ((sp + 112#64) ↦₆₄ (sp + 3416#64)) ∗
       ((sp + 120#64) ↦₆₄ (sp + 3400#64)) ∗
       ((sp + 128#64) ↦₆₄ (sp + 3384#64)) ∗
       ((sp + 136#64) ↦₆₄ (sp + 3368#64)) ∗
       ((sp + 144#64) ↦₆₄ (sp + 3352#64)) ∗
       ((sp + 152#64) ↦₆₄ (sp + 3336#64)) ∗
       ((sp + 160#64) ↦₆₄ (sp + 3320#64)) ∗
       ((sp + 168#64) ↦₆₄ (sp + 3304#64)) ∗
       ((sp + 176#64) ↦₆₄ (sp + 3288#64)) ∗
       ((sp + 184#64) ↦₆₄ (sp + 3272#64)) ∗
       ((sp + 192#64) ↦₆₄ (sp + 3256#64)) ∗
       ((sp + 200#64) ↦₆₄ (sp + 3240#64)) ∗
       ((sp + 208#64) ↦₆₄ (sp + 3224#64)) ∗
       ((sp + 216#64) ↦₆₄ (sp + 3208#64)) ∗
       ((sp + 224#64) ↦₆₄ (sp + 3192#64)) ∗
       ((sp + 232#64) ↦₆₄ (sp + 3176#64)) ∗
       ((sp + 240#64) ↦₆₄ (sp + 3160#64)) ∗
       ((sp + 248#64) ↦₆₄ (sp + 3144#64)) ∗
       ((sp + 256#64) ↦₆₄ (sp + 3128#64)) ∗
       ((sp + 280#64) ↦₆₄ (sp + 3112#64)) ∗
       ((sp + 320#64) ↦₆₄ (sp + 3096#64))

set_option maxHeartbeats 20000000 in
theorem table (sp : BitVec 64) :
    TableAt sp 34 = ((sp + 336#64) ↦₆₄ (sp + 3080#64)) ∗ Staged sp := by
  simp only [TableAt,Entry,slotOf,Staged,Nat.reduceAdd,Nat.reduceMul,sepConj_emp]
  frame_perm

set_option maxRecDepth 48000 in
set_option maxHeartbeats 56000000 in
theorem place (s : State) (d : Args) (hms : MemsetOk) (z16 z24 z32 z40 z48 z56 z64 z72 z80 z88 z96 z104 z112 z120 z128 z136 z144 z152 z160 z168 z176 z184 z192 z200 z208 z216 z224 z232 z240 z248 z256 z280 z320 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217654#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 544#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21773c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 544#64) →
      t.readReg64 (.gpr 20#5) = (s.sp + 566#64) →
      t.readReg64 (.gpr 21#5) = (s.sp + 3080#64) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 3080#64) 544 ∗
       ((s.sp + 16#64) ↦₆₄ (s.sp + 3592#64)) ∗
       ((s.sp + 24#64) ↦₆₄ (s.sp + 3576#64)) ∗
       ((s.sp + 32#64) ↦₆₄ (s.sp + 3560#64)) ∗
       ((s.sp + 40#64) ↦₆₄ (s.sp + 3544#64)) ∗
       ((s.sp + 48#64) ↦₆₄ (s.sp + 3528#64)) ∗
       ((s.sp + 56#64) ↦₆₄ (s.sp + 3512#64)) ∗
       ((s.sp + 64#64) ↦₆₄ (s.sp + 3608#64)) ∗
       ((s.sp + 72#64) ↦₆₄ (s.sp + 3496#64)) ∗
       ((s.sp + 80#64) ↦₆₄ (s.sp + 3480#64)) ∗
       ((s.sp + 88#64) ↦₆₄ (s.sp + 3464#64)) ∗
       ((s.sp + 96#64) ↦₆₄ (s.sp + 3448#64)) ∗
       ((s.sp + 104#64) ↦₆₄ (s.sp + 3432#64)) ∗
       ((s.sp + 112#64) ↦₆₄ (s.sp + 3416#64)) ∗
       ((s.sp + 120#64) ↦₆₄ (s.sp + 3400#64)) ∗
       ((s.sp + 128#64) ↦₆₄ (s.sp + 3384#64)) ∗
       ((s.sp + 136#64) ↦₆₄ (s.sp + 3368#64)) ∗
       ((s.sp + 144#64) ↦₆₄ (s.sp + 3352#64)) ∗
       ((s.sp + 152#64) ↦₆₄ (s.sp + 3336#64)) ∗
       ((s.sp + 160#64) ↦₆₄ (s.sp + 3320#64)) ∗
       ((s.sp + 168#64) ↦₆₄ (s.sp + 3304#64)) ∗
       ((s.sp + 176#64) ↦₆₄ (s.sp + 3288#64)) ∗
       ((s.sp + 184#64) ↦₆₄ (s.sp + 3272#64)) ∗
       ((s.sp + 192#64) ↦₆₄ (s.sp + 3256#64)) ∗
       ((s.sp + 200#64) ↦₆₄ (s.sp + 3240#64)) ∗
       ((s.sp + 208#64) ↦₆₄ (s.sp + 3224#64)) ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 3208#64)) ∗
       ((s.sp + 224#64) ↦₆₄ (s.sp + 3192#64)) ∗
       ((s.sp + 232#64) ↦₆₄ (s.sp + 3176#64)) ∗
       ((s.sp + 240#64) ↦₆₄ (s.sp + 3160#64)) ∗
       ((s.sp + 248#64) ↦₆₄ (s.sp + 3144#64)) ∗
       ((s.sp + 256#64) ↦₆₄ (s.sp + 3128#64)) ∗
       ((s.sp + 280#64) ↦₆₄ (s.sp + 3112#64)) ∗
       ((s.sp + 320#64) ↦₆₄ (s.sp + 3096#64)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 3080#64) 544 ∗
       ((s.sp + 16#64) ↦₆₄ z16) ∗
       ((s.sp + 24#64) ↦₆₄ z24) ∗
       ((s.sp + 32#64) ↦₆₄ z32) ∗
       ((s.sp + 40#64) ↦₆₄ z40) ∗
       ((s.sp + 48#64) ↦₆₄ z48) ∗
       ((s.sp + 56#64) ↦₆₄ z56) ∗
       ((s.sp + 64#64) ↦₆₄ z64) ∗
       ((s.sp + 72#64) ↦₆₄ z72) ∗
       ((s.sp + 80#64) ↦₆₄ z80) ∗
       ((s.sp + 88#64) ↦₆₄ z88) ∗
       ((s.sp + 96#64) ↦₆₄ z96) ∗
       ((s.sp + 104#64) ↦₆₄ z104) ∗
       ((s.sp + 112#64) ↦₆₄ z112) ∗
       ((s.sp + 120#64) ↦₆₄ z120) ∗
       ((s.sp + 128#64) ↦₆₄ z128) ∗
       ((s.sp + 136#64) ↦₆₄ z136) ∗
       ((s.sp + 144#64) ↦₆₄ z144) ∗
       ((s.sp + 152#64) ↦₆₄ z152) ∗
       ((s.sp + 160#64) ↦₆₄ z160) ∗
       ((s.sp + 168#64) ↦₆₄ z168) ∗
       ((s.sp + 176#64) ↦₆₄ z176) ∗
       ((s.sp + 184#64) ↦₆₄ z184) ∗
       ((s.sp + 192#64) ↦₆₄ z192) ∗
       ((s.sp + 200#64) ↦₆₄ z200) ∗
       ((s.sp + 208#64) ↦₆₄ z208) ∗
       ((s.sp + 216#64) ↦₆₄ z216) ∗
       ((s.sp + 224#64) ↦₆₄ z224) ∗
       ((s.sp + 232#64) ↦₆₄ z232) ∗
       ((s.sp + 240#64) ↦₆₄ z240) ∗
       ((s.sp + 248#64) ↦₆₄ z248) ∗
       ((s.sp + 256#64) ↦₆₄ z256) ∗
       ((s.sp + 280#64) ↦₆₄ z280) ∗
       ((s.sp + 320#64) ↦₆₄ z320) ∗ F) post := by
  have hcode := fpk16_hasCode
  wp_sym_steps 58
  refine Harness.Sha2.Sched.pre_eq ?_ (call_memset hms _ (s.sp + 3080#64) 0#8 544 (by decide)
    (((s.sp + 16#64) ↦₆₄ (s.sp + 3592#64)) ∗
       ((s.sp + 24#64) ↦₆₄ (s.sp + 3576#64)) ∗
       ((s.sp + 32#64) ↦₆₄ (s.sp + 3560#64)) ∗
       ((s.sp + 40#64) ↦₆₄ (s.sp + 3544#64)) ∗
       ((s.sp + 48#64) ↦₆₄ (s.sp + 3528#64)) ∗
       ((s.sp + 56#64) ↦₆₄ (s.sp + 3512#64)) ∗
       ((s.sp + 64#64) ↦₆₄ (s.sp + 3608#64)) ∗
       ((s.sp + 72#64) ↦₆₄ (s.sp + 3496#64)) ∗
       ((s.sp + 80#64) ↦₆₄ (s.sp + 3480#64)) ∗
       ((s.sp + 88#64) ↦₆₄ (s.sp + 3464#64)) ∗
       ((s.sp + 96#64) ↦₆₄ (s.sp + 3448#64)) ∗
       ((s.sp + 104#64) ↦₆₄ (s.sp + 3432#64)) ∗
       ((s.sp + 112#64) ↦₆₄ (s.sp + 3416#64)) ∗
       ((s.sp + 120#64) ↦₆₄ (s.sp + 3400#64)) ∗
       ((s.sp + 128#64) ↦₆₄ (s.sp + 3384#64)) ∗
       ((s.sp + 136#64) ↦₆₄ (s.sp + 3368#64)) ∗
       ((s.sp + 144#64) ↦₆₄ (s.sp + 3352#64)) ∗
       ((s.sp + 152#64) ↦₆₄ (s.sp + 3336#64)) ∗
       ((s.sp + 160#64) ↦₆₄ (s.sp + 3320#64)) ∗
       ((s.sp + 168#64) ↦₆₄ (s.sp + 3304#64)) ∗
       ((s.sp + 176#64) ↦₆₄ (s.sp + 3288#64)) ∗
       ((s.sp + 184#64) ↦₆₄ (s.sp + 3272#64)) ∗
       ((s.sp + 192#64) ↦₆₄ (s.sp + 3256#64)) ∗
       ((s.sp + 200#64) ↦₆₄ (s.sp + 3240#64)) ∗
       ((s.sp + 208#64) ↦₆₄ (s.sp + 3224#64)) ∗
       ((s.sp + 216#64) ↦₆₄ (s.sp + 3208#64)) ∗
       ((s.sp + 224#64) ↦₆₄ (s.sp + 3192#64)) ∗
       ((s.sp + 232#64) ↦₆₄ (s.sp + 3176#64)) ∗
       ((s.sp + 240#64) ↦₆₄ (s.sp + 3160#64)) ∗
       ((s.sp + 248#64) ↦₆₄ (s.sp + 3144#64)) ∗
       ((s.sp + 256#64) ↦₆₄ (s.sp + 3128#64)) ∗
       ((s.sp + 280#64) ↦₆₄ (s.sp + 3112#64)) ∗
       ((s.sp + 320#64) ↦₆₄ (s.sp + 3096#64)) ∗
       F) 0x21773c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · try frame_perm
  · simp [wp_norm]
  · simp [wp_norm,hrun]
  · unfold State.spAligned at *;simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro t tp tr ta ts ct _
  refine SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length
    (List.length_replicate (n := 544) (a := 0#8)))) (next t tp tr ta (by simp only [wp_norm,ts]) ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm,ct.1,x19]
  · simp [wp_norm,ct.2.1]
  · simp [wp_norm,ct.2.2.1]
  · simp [wp_norm,ct.2.2.2.2.2.2.2.1,x26]
  · simp [wp_norm,ct.2.2.2.2.2.2.2.2.2.1,x28]
  · simpa only [wp_norm] using (KeepRegsV.of_calleeSaved (rs := []) (by simp) ct).2.2

set_option maxHeartbeats 30000000 in
theorem prime (s : State) (d : Args) (hms : MemsetOk)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217654#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (x19 : s.readReg64 (.gpr 19#5) = (s.sp + 544#64))
    (x26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a)
    (x28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k)
    (next : ∀ t : State, t.pc = 0x21773c#64 → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      t.readReg64 (.gpr 19#5) = (s.sp + 544#64) →
      t.readReg64 (.gpr 20#5) = (s.sp + 566#64) →
      t.readReg64 (.gpr 21#5) = (s.sp + 3080#64) →
      t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d.a →
      t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 d.k → calleeSavedVRegs t = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target t
      (memRegion (s.sp + 3080#64) 544 ∗
       Staged s.sp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 3080#64) 544 ∗
       memRegion (s.sp + 16#64) 248 ∗
       memRegion (s.sp + 280#64) 8 ∗
       memRegion (s.sp + 320#64) 8 ∗ F) post := by
  rw [memRegion_split' (b := (s.sp + 16#64)) (N := 248) (n := 8) (k := 240)
      (b' := (s.sp + 24#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 24#64)) (N := 240) (n := 8) (k := 232)
      (b' := (s.sp + 32#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 32#64)) (N := 232) (n := 8) (k := 224)
      (b' := (s.sp + 40#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 40#64)) (N := 224) (n := 8) (k := 216)
      (b' := (s.sp + 48#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 48#64)) (N := 216) (n := 8) (k := 208)
      (b' := (s.sp + 56#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 56#64)) (N := 208) (n := 8) (k := 200)
      (b' := (s.sp + 64#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 64#64)) (N := 200) (n := 8) (k := 192)
      (b' := (s.sp + 72#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 72#64)) (N := 192) (n := 8) (k := 184)
      (b' := (s.sp + 80#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 80#64)) (N := 184) (n := 8) (k := 176)
      (b' := (s.sp + 88#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 88#64)) (N := 176) (n := 8) (k := 168)
      (b' := (s.sp + 96#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 96#64)) (N := 168) (n := 8) (k := 160)
      (b' := (s.sp + 104#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 104#64)) (N := 160) (n := 8) (k := 152)
      (b' := (s.sp + 112#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 112#64)) (N := 152) (n := 8) (k := 144)
      (b' := (s.sp + 120#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 120#64)) (N := 144) (n := 8) (k := 136)
      (b' := (s.sp + 128#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 128#64)) (N := 136) (n := 8) (k := 128)
      (b' := (s.sp + 136#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 136#64)) (N := 128) (n := 8) (k := 120)
      (b' := (s.sp + 144#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 144#64)) (N := 120) (n := 8) (k := 112)
      (b' := (s.sp + 152#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 152#64)) (N := 112) (n := 8) (k := 104)
      (b' := (s.sp + 160#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 160#64)) (N := 104) (n := 8) (k := 96)
      (b' := (s.sp + 168#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 168#64)) (N := 96) (n := 8) (k := 88)
      (b' := (s.sp + 176#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 176#64)) (N := 88) (n := 8) (k := 80)
      (b' := (s.sp + 184#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 184#64)) (N := 80) (n := 8) (k := 72)
      (b' := (s.sp + 192#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 192#64)) (N := 72) (n := 8) (k := 64)
      (b' := (s.sp + 200#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 200#64)) (N := 64) (n := 8) (k := 56)
      (b' := (s.sp + 208#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 208#64)) (N := 56) (n := 8) (k := 48)
      (b' := (s.sp + 216#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 216#64)) (N := 48) (n := 8) (k := 40)
      (b' := (s.sp + 224#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 224#64)) (N := 40) (n := 8) (k := 32)
      (b' := (s.sp + 232#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 232#64)) (N := 32) (n := 8) (k := 24)
      (b' := (s.sp + 240#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 240#64)) (N := 24) (n := 8) (k := 16)
      (b' := (s.sp + 248#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := (s.sp + 248#64)) (N := 16) (n := 8) (k := 8)
      (b' := (s.sp + 256#64)) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun z320 => ?_
  refine SepWP.exists_elim fun z280 => ?_
  refine SepWP.exists_elim fun z256 => ?_
  refine SepWP.exists_elim fun z248 => ?_
  refine SepWP.exists_elim fun z240 => ?_
  refine SepWP.exists_elim fun z232 => ?_
  refine SepWP.exists_elim fun z224 => ?_
  refine SepWP.exists_elim fun z216 => ?_
  refine SepWP.exists_elim fun z208 => ?_
  refine SepWP.exists_elim fun z200 => ?_
  refine SepWP.exists_elim fun z192 => ?_
  refine SepWP.exists_elim fun z184 => ?_
  refine SepWP.exists_elim fun z176 => ?_
  refine SepWP.exists_elim fun z168 => ?_
  refine SepWP.exists_elim fun z160 => ?_
  refine SepWP.exists_elim fun z152 => ?_
  refine SepWP.exists_elim fun z144 => ?_
  refine SepWP.exists_elim fun z136 => ?_
  refine SepWP.exists_elim fun z128 => ?_
  refine SepWP.exists_elim fun z120 => ?_
  refine SepWP.exists_elim fun z112 => ?_
  refine SepWP.exists_elim fun z104 => ?_
  refine SepWP.exists_elim fun z96 => ?_
  refine SepWP.exists_elim fun z88 => ?_
  refine SepWP.exists_elim fun z80 => ?_
  refine SepWP.exists_elim fun z72 => ?_
  refine SepWP.exists_elim fun z64 => ?_
  refine SepWP.exists_elim fun z56 => ?_
  refine SepWP.exists_elim fun z48 => ?_
  refine SepWP.exists_elim fun z40 => ?_
  refine SepWP.exists_elim fun z32 => ?_
  refine SepWP.exists_elim fun z24 => ?_
  refine SepWP.exists_elim fun z16 => ?_
  simp only [Staged,sepConj_assoc] at next ⊢
  exact place s d hms z16 z24 z32 z40 z48 z56 z64 z72 z80 z88 z96 z104 z112 z120 z128 z136 z144 z152 z160 z168 z176 z184 z192 z200 z208 z216 z224 z232 z240 z248 z256 z280 z320 F target post hpc hrun hal x19 x26 x28 next

end Harness.Sha2.Fpk16
