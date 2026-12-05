import Platformadapter.ExportsProgram
import Facade.Keygen
open Aeneas Aeneas.Std Result
open slh_dsa
namespace slh_dsa.PlatformExports

/-- Overwriting the DER buffer always returns. -/
private theorem wipe {N : Usize} (a : Std.Array U8 N) :
    ∃ t, Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a = ok t := by
  unfold Array.Insts.ZeroizeZeroize.zeroize
  have h := List.mapM_with_length_spec (post := fun _ (_ : U8) => True) (l := a.val)
    (f := (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes).zeroize)
    (by intro i hi; change ok 0#u8 ⦃ _ => True ⦄; simp)
  obtain ⟨xs, hx, _⟩ := _root_.slhdsa.spec_imp_exists h
  simp [hx]

/-- The public and secret document callbacks run on exactly the fixed prefix
and the supplied key bytes. This includes a failing document constructor. -/
def WritersCorrect {P Sk Vk Sig Rand} (C : params.Core P (Std.Array U8 Sk) (Std.Array U8 Vk) (Std.Array U8 Sig) Rand)
    {HK HV} (secretHeader : Std.Array U8 HK) (publicHeader : Std.Array U8 HV)
    (privateLen publicLen : Usize) (hs : privateLen.val=HK.val+Sk.val) (hv : publicLen.val=HV.val+Vk.val) : Prop :=
  (∀ (T F : Type) (cb : core.ops.function.FnOnce F (Slice U8) T) (f : F) (key : Slice U8) (size : key.length=Sk.val),
    C.with_pkcs8 cb key f = (do
      let t ← cb.call_once f (Slice.from (secretHeader.val++key.val)
        (by simp; change HK.val+key.length≤Usize.max; rw [size,←hs]; scalar_tac))
      ok (some t))) ∧
  (∀ (T F : Type) (cb : core.ops.function.FnOnce F (Slice U8) T) (f : F) (key : Slice U8) (size : key.length=Vk.val),
    C.with_spki cb key f = (do
      let t ← cb.call_once f (Slice.from (publicHeader.val++key.val)
        (by simp; change HV.val+key.length≤Usize.max; rw [size,←hv]; scalar_tac))
      ok (some t)))

local macro "writer_proof" coreId:ident priv:term:max pub:term:max plen:term:max vlen:term:max : tactic => do
  let pk := Lean.mkIdent (coreId.getId ++ `with_pkcs8)
  let sp := Lean.mkIdent (coreId.getId ++ `with_spki)
  `(tactic| (
  constructor
  · intro T F cb f key size
    change $pk:ident cb key f = _
    unfold $pk:ident
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry]
    obtain ⟨⟨b,s⟩,eq,hb,hv,-⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.adapter_der_encode_into_spec ($priv).to_slice key (Array.repeat $plen 0#u8).to_slice
        (by simp [Slice.length, size] <;> scalar_tac))
    have btrue : b = true := hb.mpr (by simp [Slice.length, size])
    subst btrue
    have sv : s.val = ($priv).val ++ key.val := by simpa using hv rfl
    have fit : s.val.length = ($plen).val := by rw [sv]; simp [size]
    have buf : ((Array.repeat $plen 0#u8).from_slice s).to_slice = Slice.from (($priv).val ++ key.val)
        (by rw [← sv]; exact s.property) := by
      apply Slice.ext
      rw [Array.val_to_slice, Array.from_slice_val _ _ fit, Slice.from_val]
      exact sv
    obtain ⟨_, wiped⟩ := wipe ((Array.repeat $plen 0#u8).from_slice s)
    rw [eq]
    simp [buf, wiped]
  · intro T F cb f key size
    change $sp:ident cb key f = _
    unfold $sp:ident
    simp only [lift, bind_ok, Array.to_slice_mut, uncurry]
    obtain ⟨⟨b,s⟩,eq,hb,hv,-⟩ := _root_.slhdsa.spec_imp_exists
      (_root_.slhdsa.adapter_der_encode_into_spec ($pub).to_slice key (Array.repeat $vlen 0#u8).to_slice
        (by simp [Slice.length, size] <;> scalar_tac))
    have btrue : b = true := hb.mpr (by simp [Slice.length, size])
    subst btrue
    have sv : s.val = ($pub).val ++ key.val := by simpa using hv rfl
    have fit : s.val.length = ($vlen).val := by rw [sv]; simp [size]
    have buf : ((Array.repeat $vlen 0#u8).from_slice s).to_slice = Slice.from (($pub).val ++ key.val)
        (by rw [← sv]; exact s.property) := by
      apply Slice.ext
      rw [Array.val_to_slice, Array.from_slice_val _ _ fit, Slice.from_val]
      exact sv
    obtain ⟨_, wiped⟩ := wipe ((Array.repeat $vlen 0#u8).from_slice s)
    rw [eq]
    simp [buf, wiped]))

local macro "set_writers " lemmaId:ident coreId:ident secret:ident publicHeader:ident plen:term:max vlen:term:max : command =>
  `(theorem $lemmaId : WritersCorrect $coreId $secret $publicHeader $plen $vlen (by decide) (by decide) := by
      writer_proof $coreId $secret $publicHeader $plen $vlen)

set_writers sha2_128s_writers params.Sha2_128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816
  _root_.slhdsa.sets.sha2_128s.PKCS8_PREFIX _root_.slhdsa.sets.sha2_128s.SPKI_PREFIX 84#usize 50#usize
set_writers sha2_128f_writers params.Sha2_128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816
  _root_.slhdsa.sets.sha2_128f.PKCS8_PREFIX _root_.slhdsa.sets.sha2_128f.SPKI_PREFIX 84#usize 50#usize
set_writers sha2_192s_writers params.Sha2_192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824
  _root_.slhdsa.sets.sha2_192s.PKCS8_PREFIX _root_.slhdsa.sets.sha2_192s.SPKI_PREFIX 116#usize 66#usize
set_writers sha2_192f_writers params.Sha2_192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824
  _root_.slhdsa.sets.sha2_192f.PKCS8_PREFIX _root_.slhdsa.sets.sha2_192f.SPKI_PREFIX 116#usize 66#usize
set_writers sha2_256s_writers params.Sha2_256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832
  _root_.slhdsa.sets.sha2_256s.PKCS8_PREFIX _root_.slhdsa.sets.sha2_256s.SPKI_PREFIX 150#usize 82#usize
set_writers sha2_256f_writers params.Sha2_256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832
  _root_.slhdsa.sets.sha2_256f.PKCS8_PREFIX _root_.slhdsa.sets.sha2_256f.SPKI_PREFIX 150#usize 82#usize
set_writers shake_128s_writers params.Shake128s.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU87856ArrayU816
  _root_.slhdsa.sets.shake_128s.PKCS8_PREFIX _root_.slhdsa.sets.shake_128s.SPKI_PREFIX 84#usize 50#usize
set_writers shake_128f_writers params.Shake128f.Insts.Slh_dsaParamsCoreArrayU864ArrayU832ArrayU817088ArrayU816
  _root_.slhdsa.sets.shake_128f.PKCS8_PREFIX _root_.slhdsa.sets.shake_128f.SPKI_PREFIX 84#usize 50#usize
set_writers shake_192s_writers params.Shake192s.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU816224ArrayU824
  _root_.slhdsa.sets.shake_192s.PKCS8_PREFIX _root_.slhdsa.sets.shake_192s.SPKI_PREFIX 116#usize 66#usize
set_writers shake_192f_writers params.Shake192f.Insts.Slh_dsaParamsCoreArrayU896ArrayU848ArrayU835664ArrayU824
  _root_.slhdsa.sets.shake_192f.PKCS8_PREFIX _root_.slhdsa.sets.shake_192f.SPKI_PREFIX 116#usize 66#usize
set_writers shake_256s_writers params.Shake256s.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU829792ArrayU832
  _root_.slhdsa.sets.shake_256s.PKCS8_PREFIX _root_.slhdsa.sets.shake_256s.SPKI_PREFIX 150#usize 82#usize
set_writers shake_256f_writers params.Shake256f.Insts.Slh_dsaParamsCoreArrayU8128ArrayU864ArrayU849856ArrayU832
  _root_.slhdsa.sets.shake_256f.PKCS8_PREFIX _root_.slhdsa.sets.shake_256f.SPKI_PREFIX 150#usize 82#usize

end slh_dsa.PlatformExports
