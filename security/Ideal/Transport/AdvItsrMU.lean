import Ideal.Transport.AdvItsr
import Reduction.MultiUserItsrLazy
import Reduction.MultiUserBytes

/-!
# Core-invariance of the multi-user ITSR adversary `MultiUser.bItsrMUL n A`

For an `n`-user byte-level forger `S`, the lazy multi-user ITSR adversary built from
`bytesToTypedMU S` over `setPrf prims prf pm` is the one over `prims` (`bItsrMUL_setPrf`): the
open program does not use `PRF`, `PRF_msg`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security

namespace Ideal.Transport

open Reduction Reduction.MultiUser

set_option linter.unusedSectionVars false

/-- `krfl`, after removing metadata and instantiating the goal (checked by the kernel only). -/
elab "krflM" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainGoal
  let t ← Lean.instantiateMVars (← g.getType)
  let t ← Lean.Meta.whnfR t
  let some (_, a, _) := t.consumeMData.eq? | throwError "krflM: not an equality {t}"
  let pf ← Lean.Meta.mkEqRefl a
  g.assign pf
  Lean.Elab.Tactic.replaceMainGoal []

section ItsrMU

variable {vp : ValidatedParams} (prims : Primitives vp.params)
  (prf : prims.PkSeed → prims.SkSeed → Adrs → prims.Y)
  (pm : prims.SkPrf → prims.Y → List Byte → prims.Y)
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable (n : ℕ)

/-- A program over the multi-user open interface of `setPrf prims prf pm`, read over that of
`prims` (the identity). -/
def castM {α : Type} (x : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α) :
    OracleComp (ItsrMUSpec prims n) α := by
  kexact x

theorem castM_bind {α β : Type} (x : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α)
    (f : α → OracleComp (ItsrMUSpec (setPrf prims prf pm) n) β) :
    castM prims prf pm n (x >>= f) = castM prims prf pm n x >>= fun a => castM prims prf pm n (f a) := by
  krfl

theorem castM_pure {α : Type} (a : α) :
    castM prims prf pm n (pure a : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α) = pure a := by
  krfl

theorem castM_map {α β : Type} (g : α → β) (x : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α) :
    castM prims prf pm n (g <$> x) = g <$> castM prims prf pm n x := by krfl

theorem castM_liftM {α : Type} (x : ProbComp α) :
    castM prims prf pm n (liftM x : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α) = liftM x := by
  krfl

theorem lazyRunM_setPrf {α : Type} (P : OracleComp (ItsrMUSpec (setPrf prims prf pm) n) α) :
    Lazy.lazyRun (PublicHash.impl (setPrf prims prf pm)) P =
      Lazy.lazyRun (PublicHash.impl prims) (castM prims prf pm n P) := by krfl

theorem castM_openKeygenMU (j : Fin n) (pkSeed : prims.PkSeed) :
    castM prims prf pm n (openKeygenMU (prims := setPrf prims prf pm) n j pkSeed) =
      openKeygenMU n j pkSeed := by krfl

theorem castM_keysL (seeds : List prims.PkSeed) (js : List (Fin n)) :
    castM prims prf pm n (keysL (prims := setPrf prims prf pm) n seeds js) =
      List.map (trPk _ prf pm) <$> keysL n seeds js := by
  induction js with
  | nil => simp only [keysL, castM_pure, map_pure, List.map_nil]
  | cons j js ih =>
    simp only [keysL, castM_bind, castM_pure, ih, map_bind, bind_map_left, map_pure,
      List.map_cons]
    krfl


theorem castM_itsrRL (j : ℕ) (pk : PublicKeyCore prims.core) (d : prims.Y × List Byte)
    (c : MsgCache prims n) :
    castM prims prf pm n ((itsrRL (prims := setPrf prims prf pm) n j (trPk _ prf pm pk) d).run c) =
      (itsrRL n j pk d).run c := by krfl

theorem castM_openSignMU (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core)
    (R : prims.Y) :
    castM prims prf pm n (openSignMU (prims := setPrf prims prf pm) n j msg (trPk _ prf pm pk) R) =
      trSig _ prf pm <$> openSignMU n j msg pk R := by
  have h := lazyOpenSign_tr prims prf pm (Lazy.itsrG prims) msg pk.pkSeed pk.pkRoot R
  have h1 : castM prims prf pm n
        (openSignMU (prims := setPrf prims prf pm) n j msg (trPk _ prf pm pk) R) =
      castM prims prf pm n (simulateQ (reidx (fun d : SecIdx => (j, d)))
        (trSig _ prf pm <$> castO' prims prf pm (Lazy.itsrG prims)
          (Lazy.openSign prims (Lazy.itsrG prims) msg pk.pkSeed pk.pkRoot R))) := by
    kexact congrArg (fun Y => castM prims prf pm n (simulateQ (reidx (fun d : SecIdx => (j, d))) Y)) h
  rw [h1, simulateQ_map, castM_map]
  krflM

variable (codec : CoreWireCodec vp.params prims.core)
  (optRand : PublicKeyCore prims.core → ProbComp prims.Y)
  (optRand' : PublicKeyCore (setPrfC prims.core prf pm) → ProbComp prims.Y)
  (hopt : ∀ pk, optRand' (trPk _ prf pm pk) = optRand pk)
  (pkSeedDist : ProbComp prims.PkSeed)

include hopt in
theorem castM_sigL (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte)
    (c : MsgCache prims n) :
    castM prims prf pm n ((sigL (prims := setPrf prims prf pm) optRand' n
        (pks.map (trPk _ prf pm)) im).run c) =
      (fun z => (z.1.map (trSig _ prf pm), z.2)) <$> (sigL optRand n pks im).run c := by
  unfold sigL
  rw [List.getElem?_map]
  rcases pks[im.1]? with _ | pk
  · simp only [Option.map_none, StateT.run_pure, castM_pure, map_pure, Option.map_none]
  · by_cases hj : im.1 < n
    · simp only [Option.map_some, hj, ↓reduceDIte, StateT.run_map, StateT.run_bind,
        StateT.run_monadLift, monadLift_self, castM_bind, castM_pure, castM_liftM,
        hopt, castM_openSignMU, bind_assoc, pure_bind, map_bind, bind_map_left, map_pure]
      krfl
    · simp [hj, castM_pure]

/-- The multi-user signing log, transported entry-wise. -/
def trMULog (log : MULog vp prims) : MULog vp (setPrf prims prf pm) :=
  log.map fun e => ⟨e.1, e.2.map (trSig _ prf pm)⟩

/-- The state of the multi-user run, transported. -/
def trSt (s : MULog vp prims × MsgCache prims n) :
    MULog vp (setPrf prims prf pm) × MsgCache prims n :=
  (trMULog prims prf pm s.1, s.2)

include hopt in
theorem castM_runStep (pks : List (PublicKeyCore prims.core))
    (t : (unifSpec + ((ℕ × List Byte) →ₒ Option (List Byte))).Domain)
    (s : MULog vp prims × MsgCache prims n) :
    castM prims prf pm n
        (((implL (prims := setPrf prims prf pm) optRand' n (pks.map (trPk _ prf pm)) ∘ₛ
          Coded.signingImpl ((bytesView vp (setPrf prims prf pm) (trCodec _ prf pm codec)
            optRand' pkSeedDist).mu n)) t).run (trSt prims prf pm n s)) =
      (fun z => (z.1, trSt prims prf pm n z.2)) <$>
        ((implL optRand n pks ∘ₛ
          Coded.signingImpl ((bytesView vp prims codec optRand pkSeedDist).mu n)) t).run s := by
  rcases t with k | im
  · simp only [QueryImpl.apply_compose, Coded.signingImpl, simulateQ_HasQuery_query]
    simp only [implL]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
      QueryImpl.liftTarget_apply_run]
    simp only [QueryImpl.ofLift_apply, castM_map, Functor.map_map]
    krflM
  · simp only [QueryImpl.apply_compose, Coded.signingImpl, simulateQ_map, simulateQ_HasQuery_query,
      StateT.run_map, castM_map, Functor.map_map]
    change _ <$> castM prims prf pm n
        ((sigL (prims := setPrf prims prf pm) optRand' n (pks.map (trPk _ prf pm)) im).run
          (trSt prims prf pm n s).2 >>= fun x =>
          pure (x.1, ((trSt prims prf pm n s).1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp (setPrfC prims.core prf pm)))], x.2))) =
      _ <$> ((sigL optRand n pks im).run s.2 >>= fun x =>
        pure (x.1, (s.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
          Option (GeneralScheme.SignatureCore vp prims.core))], x.2)))
    rw [castM_bind, castM_sigL prims prf pm n optRand optRand' hopt]
    simp only [trSt, bind_map_left, castM_pure, map_bind, map_pure]
    refine bind_congr fun x => ?_
    simp only [trMULog, List.map_append, List.map_cons, List.map_nil, Coded.View.mu, bytesView,
      Option.map_map, Function.comp_def, encodeSignature_tr]

include hopt in
theorem castM_run (pks : List (PublicKeyCore prims.core)) {β : Type}
    (X : OracleComp (unifSpec + ((ℕ × List Byte) →ₒ Option (List Byte))) β)
    (s : MULog vp prims × MsgCache prims n) :
    castM prims prf pm n
        ((simulateQ (implL (prims := setPrf prims prf pm) optRand' n (pks.map (trPk _ prf pm)) ∘ₛ
          Coded.signingImpl ((bytesView vp (setPrf prims prf pm) (trCodec _ prf pm codec)
            optRand' pkSeedDist).mu n)) X).run (trSt prims prf pm n s)) =
      (fun z => (z.1, trSt prims prf pm n z.2)) <$>
        (simulateQ (implL optRand n pks ∘ₛ
          Coded.signingImpl ((bytesView vp prims codec optRand pkSeedDist).mu n)) X).run s := by
  induction X using OracleComp.inductionOn generalizing s with
  | pure a => simp only [simulateQ_pure, StateT.run_pure, castM_pure, map_pure]
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, castM_bind]
    rw [castM_runStep prims prf pm n codec optRand optRand' hopt pkSeedDist pks t s]
    simp only [bind_map_left, ih, map_bind]

theorem readForgeryMU_tr (out : (ℕ × List Byte) × Option (List Byte)) :
    Coded.readForgery ((bytesView vp (setPrf prims prf pm) (trCodec _ prf pm codec) optRand'
        pkSeedDist).mu n) none out =
      (out.1, ((Coded.readForgery ((bytesView vp prims codec optRand pkSeedDist).mu n) none
        out).2).map (trSig _ prf pm)) := by
  obtain ⟨im, _ | b⟩ := out
  · rfl
  · simp only [Coded.readForgery, Coded.View.mu, bytesView, decodeSignature_tr]
    cases decodeSignature vp codec b <;> rfl

theorem candL_tr (pks : List (PublicKeyCore prims.core)) (z : MUOut vp prims) :
    candL (pks.map (trPk _ prf pm)) ((z.1.1, z.1.2.map (trSig _ prf pm)),
      trMULog prims prf pm z.2) = candL pks z := by
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold candL
  rw [List.getElem?_map]
  cases pks[j]? <;> cases σ <;> rfl

variable (S : List (List Byte) →
  OracleComp (unifSpec + ((ℕ × List Byte) →ₒ Option (List Byte))) ((ℕ × List Byte) × Option (List Byte)))

set_option quotPrecheck false in
/-- The typed `n`-user forger over `prims` built from the byte-level main `S`. -/
local notation "AbaseM" =>
  (bytesToTypedMU (n := n) (prims := prims) (codec := codec) (optRand := optRand)
    (pkSeedDist := pkSeedDist) ⟨S⟩)

set_option quotPrecheck false in
/-- The typed `n`-user forger over `setPrf prims prf pm` built from the same main `S`. -/
local notation "AsetM" =>
  (bytesToTypedMU (n := n) (prims := setPrf prims prf pm) (codec := trCodec _ prf pm codec)
    (optRand := optRand') (pkSeedDist := pkSeedDist) ⟨S⟩)

include hopt in
theorem castM_forgerRun (pks : List (PublicKeyCore prims.core)) :
    castM prims prf pm n ((simulateQ (implL (prims := setPrf prims prf pm) optRand' n
        (pks.map (trPk _ prf pm))) ((AsetM).main (pks.map (trPk _ prf pm)))).run ([], ∅)) =
      (fun z => ((z.1.1, z.1.2.map (trSig _ prf pm)), trSt prims prf pm n z.2)) <$>
        (simulateQ (implL optRand n pks) ((AbaseM).main pks)).run ([], ∅) := by
  unfold bytesToTypedMU Coded.reduceS
  dsimp only
  rw [simulateQ_map, simulateQ_map, ← QueryImpl.simulateQ_compose,
    ← QueryImpl.simulateQ_compose]
  have hpk : ((bytesView vp (setPrf prims prf pm) (trCodec _ prf pm codec) optRand'
      pkSeedDist).mu n).encPk (pks.map (trPk _ prf pm)) =
      ((bytesView vp prims codec optRand pkSeedDist).mu n).encPk pks := by
    simp only [Coded.View.mu, bytesView, List.map_map, Function.comp_def, encodePublicKey_tr]
  rw [hpk, StateT.run_map, StateT.run_map, castM_map]
  have hr := castM_run prims prf pm n codec optRand optRand' hopt pkSeedDist pks
    (S (((bytesView vp prims codec optRand pkSeedDist).mu n).encPk pks)) ([], ∅)
  simp only [trSt, trMULog, List.map_nil] at hr
  erw [hr]
  simp only [Functor.map_map, readForgeryMU_tr prims prf pm n codec optRand optRand' pkSeedDist]
  rfl

include hopt in
/-- The open multi-user ITSR program. -/
theorem itsrOpenMU_setPrf :
    castM prims prf pm n (itsrOpenMU n AsetM) = itsrOpenMU n AbaseM := by
  unfold itsrOpenMU
  simp only [castM_bind, castM_liftM, castM_pure]
  refine bind_congr fun seeds => ?_
  rw [castM_keysL, bind_map_left]
  refine bind_congr fun pks => ?_
  rw [castM_forgerRun prims prf pm n codec optRand optRand' hopt pkSeedDist S pks, bind_map_left]
  refine bind_congr fun z => ?_
  exact congrArg pure (candL_tr prims prf pm pks (z.1, z.2.1))

include hopt in
/-- **The lazy multi-user ITSR adversary over `setPrf prims prf pm` is the one over `prims`.** -/
theorem bItsrMUL_setPrf : bItsrMUL n AsetM = bItsrMUL n AbaseM := by
  unfold bItsrMUL
  congr 1
  rw [lazyRunM_setPrf, itsrOpenMU_setPrf prims prf pm n codec optRand optRand' hopt pkSeedDist S]

include hopt in
/-- The ITSR advantage does not depend on `PRF`, `PRF_msg`. -/
theorem bItsrMUL_advantage_setPrf :
    KeyedHash.ITSRAdvantage (bItsrMUL n AsetM) = KeyedHash.ITSRAdvantage (bItsrMUL n AbaseM) :=
  congrArg KeyedHash.ITSRAdvantage
    (bItsrMUL_setPrf prims prf pm n codec optRand optRand' hopt pkSeedDist S)

end ItsrMU

end Ideal.Transport
