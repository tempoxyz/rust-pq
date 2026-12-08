import ShakeVCVio.Primitives
import ME2E.ShakeRust

/-! The extracted SHAKE functions, stated on VCVio's 'shakePrimitives' and 'shakeWireCodec'. -/
namespace ShakeVCVio
open SLHDSA SLHDSA.Concrete _root_.MLink Reduction

theorem codec_heq {p : Params} {c₁ c₂ : CorePrimitives p} (h : c₁ = c₂)
    (x : CoreWireCodec p c₁) (y : CoreWireCodec p c₂)
    (h1 : HEq x.pkSeed y.pkSeed) (h2 : HEq x.skSeed y.skSeed) (h3 : HEq x.skPrf y.skPrf)
    (h4 : HEq x.y y.y) : HEq x y := by
  subst h
  cases x; cases y
  cases h1; cases h2; cases h3; cases h4
  rfl

theorem wireCodec_heq (p : Params) : HEq (ShakeSecurity.wireCodec p) (shakeWireCodec p) :=
  codec_heq (by rw [primitives_eq]) _ _ HEq.rfl HEq.rfl HEq.rfl HEq.rfl

section
variable {vp : ValidatedParams} {P Q : Primitives vp.params} [iP : DecidableEq P.Y] [iQ : DecidableEq Q.Y]
  {cP : CoreWireCodec vp.params P.core} {cQ : CoreWireCodec vp.params Q.core}

omit iP iQ in
theorem byteKeygen_congr (h : P = Q) (hc : HEq cP cQ) {a : P.SkSeed} {a' : Q.SkSeed} {b : P.SkPrf}
    {b' : Q.SkPrf} {c : P.PkSeed} {c' : Q.PkSeed} (ha : HEq a a') (hb : HEq b b') (hc' : HEq c c') :
    byteKeygen vp P cP a b c = byteKeygen vp Q cQ a' b' c' := by
  subst h; cases hc; cases ha; cases hb; cases hc'
  rfl

theorem byteSign_congr (h : P = Q) (hc : HEq cP cQ) (m sk : List SLHDSA.Byte) {r : P.Y} {r' : Q.Y}
    (hr : HEq r r') : byteSign vp P cP m sk r = byteSign vp Q cQ m sk r' := by
  subst h; cases hc; cases hr; cases Subsingleton.elim iP iQ
  rfl

theorem byteVerify_congr (h : P = Q) (hc : HEq cP cQ) (m sig pk : List SLHDSA.Byte) :
    byteVerify vp P cP m sig pk = byteVerify vp Q cQ m sig pk := by
  subst h; cases hc; cases Subsingleton.elim iP iQ
  rfl

theorem byteSignPure_congr (h : P = Q) (hc : HEq cP cQ) (m ctx sk : List SLHDSA.Byte) {r : P.Y} {r' : Q.Y}
    (hr : HEq r r') : byteSignPure vp P cP m ctx sk r = byteSignPure vp Q cQ m ctx sk r' := by
  subst h; cases hc; cases hr; cases Subsingleton.elim iP iQ
  rfl

theorem byteVerifyPure_congr (h : P = Q) (hc : HEq cP cQ) (m sig ctx pk : List SLHDSA.Byte) :
    byteVerifyPure vp P cP m sig ctx pk = byteVerifyPure vp Q cQ m sig ctx pk := by
  subst h; cases hc; cases Subsingleton.elim iP iQ
  rfl
end

end ShakeVCVio

namespace ShakeVCVio.Rust
open Aeneas Aeneas.Std Result MLink slhdsa SLHDSA SLHDSA.Concrete Reduction ME2E ShakeSecurity.Rust

variable (S : Sha2Set)

theorem keygen (skSeed skPrf pkSeed : Array U8 (width S)) (sk pk : Slice U8)
    (hs : sk.length = 4 * (width S).val) (hp : pk.length = 2 * (width S).val) :
    shake.slh.slh_keygen_internal (rustParams S) skSeed skPrf pkSeed sk pk ⦃ r =>
      (wire r.2.val, wire r.1.val) = byteKeygen S.vp (shakePrimitives S.vp.params)
        (shakeWireCodec S.vp.params) (node S skSeed) (node S skPrf) (node S pkSeed) ⦄ := by
  apply WP.spec_mono (ShakeSecurity.Rust.keygen S skSeed skPrf pkSeed sk pk hs hp)
  intro r h
  rw [h]
  exact byteKeygen_congr (prims_eq S) (wireCodec_heq _) HEq.rfl HEq.rfl HEq.rfl

theorem signInternal (m sk : Slice U8) (rand : Array U8 (width S))
    (hs : sk.length = 4 * (width S).val) :
    shake.slh.slh_sign_internal (rustParams S) m sk rand ⦃ r =>
      wire r.val = byteSign S.vp (shakePrimitives S.vp.params) (shakeWireCodec S.vp.params)
        (wire m.val) (wire sk.val) (node S rand) ⦄ := by
  apply WP.spec_mono (ShakeSecurity.Rust.signInternal S m sk rand hs)
  intro r h
  rw [h]
  exact byteSign_congr (prims_eq S) (wireCodec_heq _) _ _ HEq.rfl

theorem verifyInternal (m sig pk : Slice U8) (hp : pk.length = 2 * (width S).val) :
    shake.slh.slh_verify_internal (width S) (rustParams S) m sig pk ⦃ b =>
      b = byteVerify S.vp (shakePrimitives S.vp.params) (shakeWireCodec S.vp.params)
        (wire m.val) (wire sig.val) (wire pk.val) ⦄ := by
  apply WP.spec_mono (ShakeSecurity.Rust.verifyInternal S m sig pk hp)
  intro b h
  rw [h]
  exact byteVerify_congr (prims_eq S) (wireCodec_heq _) _ _ _

theorem signPure (m ctx sk : Slice U8) (rand : Array U8 (width S))
    (hs : sk.length = 4 * (width S).val) (hm : Room m.length (msgSlack (width S).val + 257)) :
    shake.slh.slh_sign (rustParams S) m ctx sk rand ⦃ r =>
      r.map (fun v => wire v.val) = byteSignPure S.vp (shakePrimitives S.vp.params)
        (shakeWireCodec S.vp.params) (wire m.val) (wire ctx.val) (wire sk.val) (node S rand) ⦄ := by
  apply WP.spec_mono (ShakeSecurity.Rust.signPure S m ctx sk rand hs hm)
  intro r h
  rw [h]
  exact byteSignPure_congr (prims_eq S) (wireCodec_heq _) _ _ _ HEq.rfl

theorem verifyPure (m sig ctx pk : Slice U8) (hp : pk.length = 2 * (width S).val)
    (hm : Room m.length (msgSlack (width S).val + 257)) :
    shake.slh.slh_verify (width S) (rustParams S) m sig ctx pk ⦃ b =>
      b = byteVerifyPure S.vp (shakePrimitives S.vp.params) (shakeWireCodec S.vp.params)
        (wire m.val) (wire sig.val) (wire ctx.val) (wire pk.val) ⦄ := by
  apply WP.spec_mono (ShakeSecurity.Rust.verifyPure S m sig ctx pk hp hm)
  intro b h
  rw [h]
  exact byteVerifyPure_congr (prims_eq S) (wireCodec_heq _) _ _ _ _

end ShakeVCVio.Rust

