import Bridge.FP
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

abbrev ZFile := Vector (BitVec 2048) 32

def putQ (z : ZFile) (n : Nat) (x : BitVec 128) : ZFile :=
  z.set! n (Sail.BitVec.updateSubrange z[n]! 127 0 x)

/-- The 128-bit Q view, without assumptions about the high SVE lanes. -/
def QRel (s : S) (st : St) : Prop :=
  ∃ z : ZFile, st.regs.get? _Z = some z ∧ ∀ i, i < 32 → z[i]!.setWidth 128 = s.q i

theorem put_low (z : BitVec 2048) (x : BitVec 128) :
    (Sail.BitVec.updateSubrange z 127 0 x).setWidth 128 = x := by
  ext i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', hi]

theorem put_rel (s : S) (z : ZFile)
    (hz : ∀ i, i < 32 → z[i]!.setWidth 128 = s.q i) (n : Nat) (hn : n < 32) (x : BitVec 128) :
    ∀ i, i < 32 → (putQ z n x)[i]!.setWidth 128 = upd s.q n x i := by
  intro i hi
  specialize hz i hi
  by_cases h : i = n
  · subst i
    simp [putQ, Vector.set!, Vector.setIfInBounds, upd, hn, put_low, getElem!_pos]
  · simp [putQ, Vector.set!, Vector.setIfInBounds, upd, h, Ne.symm h, hn, hi, getElem!_pos] at hz ⊢
    exact hz

theorem setV (st : St) (ps : ProcState) (env : FPEnv st)
    (hps : st.regs.get? PSTATE = some ps) (hel : ps.EL = 0#2)
    (z : ZFile) (hz : st.regs.get? _Z = some z) (n : Nat) (hn : n ≤ 31) (x : BitVec 128) :
    V_set n 128 x st = .ok () {st with regs := st.regs.insert _Z (putQ z n x)} := by
  have hn' : (n : Int) ≤ 31 := by omega
  have h := vl st ps env hps hel
  have hf := env.feat
  simp [V_set, h, IsSVEEnabled, HaveSME, HaveSVE, ConstrainUnpredictableBool, __UNKNOWN_boolean,
    IsFeatureImplemented, hf, fv_sve, fv_sme, bind, EStateM.bind, PreSail.readReg, PreSail.writeReg,
    get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, pure, EStateM.pure, toBool, andM, orM, PreSail.sail_assert,
    hps, hel, PreSail.choose, undefined_bool, PreSail.undefined_bool, trivialChoiceSource,
    Sail.BitVec.zeroExtend, hz, hn', hn, putQ, vectorUpdate]
  exact ⟨rfl,rfl⟩

theorem readV (st : St) (z : ZFile) (hz : st.regs.get? _Z = some z)
    (n : Nat) (hn : n ≤ 31) :
    V_read n 128 st = .ok (z[n]!.setWidth 128) st := by
  have hn' : (n : Int) ≤ 31 := by omega
  simp [V_read, bind, EStateM.bind, PreSail.readReg, get, getThe, MonadStateOf.get,
    EStateM.get, pure, EStateM.pure, PreSail.sail_assert, hz, hn', hn, Sail.BitVec.extractLsb]
  rfl
end Bridge
