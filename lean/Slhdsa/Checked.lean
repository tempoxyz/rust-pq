import Slhdsa.Theorems
import Spec.OneTimeKeys
open Aeneas Aeneas.Std Result Std.Do
-- `vcgen` cannot yet determine the program type of these goals (Lean v4.36.0).
set_option linter.deprecated.syntax false

/-! # The compute-twice countermeasure in Rust

`util::compute_twice` runs a signer as run 0 and run 1 and releases its output only if the
two runs return the same bytes; `slh::slh_sign_internal_checked` applies it to Algorithm 19.
The run index is the only input that distinguishes the two calls, so that no translation or
optimisation can merge them, and so that a fault is modelled as a signer whose output depends
on it, as in `Spec.OneTime.run`.

* `compute_twice_spec`: for any signer, the release is nothing or a value both runs returned.
* `compute_twice_refines`: under the specification's fault model, the Rust countermeasure
  releases exactly what `Spec.OneTime.checked` releases; with `Spec.OneTime.checked_safe` the
  released trace is one-time safe (`rust_released_safe`).
* `twice_runs`: the program calls the signer exactly twice, run 0 then run 1, whatever the
  monad. The translated program is this program at `Result` (`compute_twice_eq`).
* `sign_internal_checked_spec`, `shake_sign_internal_checked_spec`: without faults, the checked
  signers return the FIPS 205 signature, for every valid parameter set.
-/

namespace slhdsa.checked

/-- `compute_twice` as a program over any monad. -/
def twice {m : Type → Type} [Monad m] {α : Type} (sign : U8 → m α) (eq : α → α → m Bool) :
    m (Option α) := do
  let a ← sign 0#u8
  let b ← sign 1#u8
  let e ← eq a b
  if e then pure (some a) else pure none

/-- The translated `compute_twice` is `twice` at `Result`. -/
theorem compute_twice_eq {F : Type} (inst : core.ops.function.Fn F U8 (alloc.vec.Vec U8)) (f : F) :
    util.compute_twice inst f =
      twice (inst.call f) (fun a b => util.bytes_eq (alloc.vec.Vec.deref a) (alloc.vec.Vec.deref b)) := by
  rfl

/-- `compute_twice` on the two runs' results. -/
theorem compute_twice_ok {F : Type} (inst : core.ops.function.Fn F U8 (alloc.vec.Vec U8)) (f : F)
    (a b : alloc.vec.Vec U8) (h0 : inst.call f 0#u8 = ok a) (h1 : inst.call f 1#u8 = ok b) :
    util.compute_twice inst f = ok (if bytes a.val = bytes b.val then some a else none) := by
  have hs : util.compute_twice inst f ⦃ r => r = if bytes a.val = bytes b.val then some a else none ⦄ := by
    unfold util.compute_twice
    simp only [h0, h1]
    step*
    all_goals simp_all [alloc.vec.Vec.deref]
  obtain ⟨r, hr, rfl⟩ := spec_imp_exists hs
  exact hr

/-- Whatever the two runs return, `compute_twice` releases nothing or a value both runs
returned. -/
theorem compute_twice_spec {F : Type} (inst : core.ops.function.Fn F U8 (alloc.vec.Vec U8)) (f : F)
    (a b : alloc.vec.Vec U8) (h0 : inst.call f 0#u8 = ok a) (h1 : inst.call f 1#u8 = ok b) :
    ⦃ ⌜ True ⌝ ⦄ util.compute_twice inst f
    ⦃ ⇓ r => ⌜ ∀ s, r = some s → s = a ∧ bytes s.val = bytes b.val ⌝ ⦄ := by
  apply WP.spec_to_mvcgen
  rw [compute_twice_ok inst f a b h0 h1]
  by_cases h : bytes a.val = bytes b.val <;> simp [h]

/-- The Rust countermeasure under the specification's fault model: when run `i` of the signer
returns the bytes of run `i` of a request (honest, or replaced by a fault),
`compute_twice` releases what `Spec.OneTime.checked` releases. -/
theorem compute_twice_refines (P : Spec.Params) (sk : Spec.Bytes) (q : Spec.OneTime.Request)
    {F : Type} (inst : core.ops.function.Fn F U8 (alloc.vec.Vec U8)) (f : F) (a b : alloc.vec.Vec U8)
    (h0 : inst.call f 0#u8 = ok a) (h1 : inst.call f 1#u8 = ok b)
    (r0 : bytes a.val = Spec.OneTime.run P sk q false) (r1 : bytes b.val = Spec.OneTime.run P sk q true) :
    ⦃ ⌜ True ⌝ ⦄ util.compute_twice inst f
    ⦃ ⇓ r => ⌜ r.map (bytes ·.val) = Spec.OneTime.checked P sk q ⌝ ⦄ := by
  apply WP.spec_to_mvcgen
  rw [compute_twice_ok inst f a b h0 h1]
  unfold Spec.OneTime.checked
  by_cases h : bytes a.val = bytes b.val <;> simp [h, ← r0, ← r1]

/-- What a sequence of checked Rust signing calls releases is one-time safe, when each call
refines `Spec.OneTime.checked` on its request (`compute_twice_refines`). -/
theorem rust_released_safe (P : Spec.Params) (hv : P.Valid) (sk : Spec.Bytes)
    (calls : List (Spec.OneTime.Request × Option (alloc.vec.Vec U8)))
    (h : ∀ c ∈ calls, c.2.map (bytes ·.val) = Spec.OneTime.checked P sk c.1) :
    Spec.OneTime.OneTimeSafe P (Spec.skPk P sk)
      (calls.filterMap fun c => c.2.map fun s => (c.1.msg, bytes s.val)) := by
  have : (calls.filterMap fun c => c.2.map fun s => (c.1.msg, bytes s.val)) =
      Spec.OneTime.released P sk (calls.map (·.1)) := by
    unfold Spec.OneTime.released
    rw [List.filterMap_map]
    apply List.filterMap_congr
    intro c hc
    simp only [Function.comp]
    rw [← h c hc]
    cases c.2 <;> rfl
  rw [this]
  exact Spec.OneTime.checked_safe P hv sk _

/-! ## The calls the program makes -/

/-- A signer that records each run index it is called with. -/
def logged {α : Type} (sign : U8 → Result α) (i : U8) : StateT (List U8) Result α := do
  modify (· ++ [i])
  liftM (sign i)

/-- The countermeasure calls the signer exactly twice, run 0 and then run 1. -/
theorem twice_runs {α : Type} (sign : U8 → Result α) (eq : α → α → Result Bool) (a b : α) (e : Bool)
    (h0 : sign 0#u8 = ok a) (h1 : sign 1#u8 = ok b) (he : eq a b = ok e) (log : List U8) :
    ⦃ fun s => ⌜ s = log ⌝ ⦄
      twice (logged sign) (fun x y => liftM (eq x y))
    ⦃ ⇓ r s => ⌜ s = log ++ [0#u8, 1#u8] ∧ r = if e then some a else none ⌝ ⦄ := by
  have hok : ∀ {β : Type} (x : β), (ok x : Result β) = pure x := fun _ => rfl
  unfold twice logged
  simp only [h0, h1, hok]
  mvcgen
  simp only [he, hok]
  mvcgen
  all_goals subst_vars; simp_all
  all_goals simp +zetaDelta

/-! ## The checked signers -/

/-- Without faults, the checked signer of `slh.rs` returns the FIPS 205 signature: what
`Spec.OneTime.checked` releases for an unfaulted request. -/
theorem sign_internal_checked_spec {N : Usize} (p : params.Params) (hp : PN p N)
    (m sk : Slice U8) (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val)
    (hm : Room m.length (msgSlack N.val)) :
    ⦃ ⌜ True ⌝ ⦄ slh.slh_sign_internal_checked p m sk addrnd
    ⦃ ⇓ r => ⌜ r.map (bytes ·.val) =
      Spec.OneTime.checked (paramsS p) (bytes sk.val) { msg := bytes m.val, addrnd := bytes addrnd.val } ∧
      r.map (bytes ·.val) = some (Spec.slhSignInternal (paramsS p) (bytes m.val) (bytes sk.val) (bytes addrnd.val)) ⌝ ⦄ := by
  obtain ⟨sig, h, hsig⟩ := generic.sign_internal_correct p hp m sk addrnd hsk hm
  have hc : ∀ i, (slh.slh_sign_internal_checked.closure.Insts.CoreOpsFunctionFnTupleU8VecU8 N).call
      (p, m, sk, addrnd) i = ok sig := fun _ => h
  apply WP.spec_to_mvcgen
  unfold slh.slh_sign_internal_checked
  rw [compute_twice_ok _ _ sig sig (hc _) (hc _)]
  simp [Spec.OneTime.checked, Spec.OneTime.run, hsig]

/-- The same for the SHAKE family. -/
theorem shake_sign_internal_checked_spec {N : Usize} (p : params.Params) (hp : PN p N)
    (m sk : Slice U8) (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val)
    (hm : Room m.length (msgSlack N.val)) :
    ⦃ ⌜ True ⌝ ⦄ shake.slh.slh_sign_internal_checked p m sk addrnd
    ⦃ ⇓ r => ⌜ r.map (bytes ·.val) =
      Spec.OneTime.checked (Shake.params p) (bytes sk.val) { msg := bytes m.val, addrnd := bytes addrnd.val } ∧
      r.map (bytes ·.val) = some (Spec.slhSignInternal (Shake.params p) (bytes m.val) (bytes sk.val) (bytes addrnd.val)) ⌝ ⦄ := by
  obtain ⟨sig, h, hsig, -⟩ := spec_imp_exists (Shake.slh_sign_internal_spec p hp m sk addrnd hsk hm)
  have hc : ∀ i, (shake.slh.slh_sign_internal_checked.closure.Insts.CoreOpsFunctionFnTupleU8VecU8 N).call
      (p, m, sk, addrnd) i = ok sig := fun _ => h
  apply WP.spec_to_mvcgen
  unfold shake.slh.slh_sign_internal_checked
  rw [compute_twice_ok _ _ sig sig (hc _) (hc _)]
  simp [Spec.OneTime.checked, Spec.OneTime.run, hsig]

end slhdsa.checked

#print axioms slhdsa.checked.compute_twice_spec
#print axioms slhdsa.checked.compute_twice_refines
#print axioms slhdsa.checked.rust_released_safe
#print axioms slhdsa.checked.twice_runs
#print axioms slhdsa.checked.sign_internal_checked_spec
#print axioms slhdsa.checked.shake_sign_internal_checked_spec
