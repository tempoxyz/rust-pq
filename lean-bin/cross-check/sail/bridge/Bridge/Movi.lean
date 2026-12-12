import Bridge.Vector
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def StepSimV (w : BitVec 32) : Prop :=
  ∀ (s : S) (st : St), Rel s st → FPEnv st → QRel s st → ∃ s' st',
    ((decode w).bind fun i => exec i s) = some s' ∧
    (bridge_step w).run st = .ok () st' ∧ Rel s' st' ∧ FPEnv st' ∧ QRel s' st' ∧
    s'.mem = s.mem ∧ st'.mem = st.mem

theorem movi_zero (st : St) (hcheck : CheckFPAdvSIMDEnabled64 () st = .ok () st) :
    decode_movi_advsimd_aarch64_instrs_vector_logical 0#5 0#1 0#1 0#1 0#1 0#1 14#4 0#1 0#1 0#1 1#1 1#1 st =
    V_set 0 128 0#128 st := by
  simp [decode_movi_advsimd_aarch64_instrs_vector_logical, execute_aarch64_instrs_vector_logical,
    undefined_ImmediateOp, PreSail.internal_pick, AdvSIMDExpandImm, bind, EStateM.bind, PreSail.readReg,
    get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, pure, EStateM.pure, Sail.BitVec.extractLsb, andM, orM, Sail.BitVec.slice, toBool,
    undefined_bitvector, PreSail.undefined_bitvector, PreSail.choose, trivialChoiceSource, hcheck, BitVec.join1, BitVec.access, BitVec.replicateBits, Zeros]
  erw [hcheck]
  rfl

theorem movi_ok : StepSimV 0x6f00e400#32 := by
  intro s st h env hv
  obtain ⟨z, hz, hq⟩ := hv
  rw [show decode 0x6f00e400#32 = some (Instr.movi2d 0 0#64) from by decide +kernel]
  have dG : ∀ pc, __DecodeA64 pc 0x6f00e400#32 = __DecodeA64_DataProcFPSIMD pc 0x6f00e400#32 :=
    fun pc => by unfold __DecodeA64; rfl
  obtain ⟨hr, hsp, hpc, ⟨ps, hps, hN, hZ, hC, hV, hSP, hEL⟩, ⟨see, hsee⟩, ⟨bt, hbt⟩⟩ := h
  simp [bridge_step, dG, __DecodeA64_DataProcFPSIMD, EStateM.run, bind, EStateM.bind, PreSail.readReg,
    PreSail.writeReg, get, getThe, MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
    EStateM.modifyGet, pure, EStateM.pure, Std.ExtDHashMap.get?_insert, hpc, hsee, hbt, hps, hsp,
    Sail.BitVec.extractLsb, andM, Sail.BitVec.slice, toBool, Option.bind, exec, next]
  let st1 : St := {st with regs := ((st.regs.insert SEE (-1)).insert __BranchTaken false).insert SEE 83}
  have h1 : FPEnv st1 := by
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩ := env
    constructor <;> simp [st1, Std.ExtDHashMap.get?_insert, *]
  have hp1 : st1.regs.get? PSTATE = some ps := by simp [st1, Std.ExtDHashMap.get?_insert, hps]
  have hz1 : st1.regs.get? _Z = some z := by simp [st1, Std.ExtDHashMap.get?_insert, hz]
  have hcheck := checkFP st1 ps h1 hp1 hEL
  have hset := setV st1 ps h1 hp1 hEL z hz1 0 (by decide) 0#128
  erw [movi_zero st1 hcheck, hset]
  simp [st1, Std.ExtDHashMap.get?_insert, EStateM.pure, EStateM.get, EStateM.modifyGet, EStateM.bind, hpc]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    have := hr i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 by omega) with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> (simp only [gprVal] at this; simp [gprVal, Std.ExtDHashMap.get?_insert, this])
  · simp [Std.ExtDHashMap.get?_insert, hsp]
  · simp [Std.ExtDHashMap.get?_insert]
  · exact ⟨ps, by simp [Std.ExtDHashMap.get?_insert, hps], hN, hZ, hC, hV, hSP, hEL⟩
  · simp [Std.ExtDHashMap.get?_insert]
  · simp [Std.ExtDHashMap.get?_insert]
  · obtain ⟨a,b,c,d,e,f,g,h,i,j,k,l⟩ := env
    constructor <;> simp [Std.ExtDHashMap.get?_insert, *]
  · exact ⟨putQ z 0 0#128, by simp [Std.ExtDHashMap.get?_insert], put_rel s z hq 0 (by decide) 0#128⟩

end Bridge
