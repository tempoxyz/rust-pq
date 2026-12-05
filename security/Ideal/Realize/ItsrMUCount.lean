import Ideal.Realize.ItsrMUReal
import Ideal.Realize.Itsr

/-!
# Queries of the multi-user ITSR realiser `itsrMUA`

For an ideal-model `n`-user forger `S` with at most `qf` compression queries, at most `qs`
signing queries **in total over the `n` users**, no signing query on a message of more than `ℓ`
bytes and an output message of at most `ℓ` bytes:

* the open `n`-user port program `itsrOpenMUP` (counts in the `predR` form of
  `Ideal/Realize/ItsrBound.lean`, which ignores secret reads): at most `qf` port queries, at most
  `qs` target queries, at most `n·keygenHashes + qs·signHashes` hash queries (the `n` key
  generations are the only per-user cost), at most `qs` `H_msg` queries, no `Thash` query at
  other than one or two values whose key has byte 9 zero, no over-long `Thash`/`H_msg`/target
  query, an output message of at most `ℓ` bytes;
* the realiser (through the lazy cache and `outerImpl`, as `itsrA_*`): `itsrMUA_raw`,
  `itsrMUA_rawP` (`≤ qf`), `itsrMUA_tgt` (`≤ qs`), `itsrMUA_chain`
  (`≤ itsrQcMU n qs = n·keygenHashes + qs·signHashes + qs`), `itsrMUA_chainP` (`≤ 2·qs`),
  `itsrMUA_chainLen` (`≤ itsrLc ℓ` blocks), `itsrMUA_tgtOK`, `itsrMUA_out`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security KeyedHash

namespace Ideal.Realize.ItsrMU

open Reduction Reduction.Lazy Reduction.MultiUser Ideal.Realize Ideal.Realize.Itsr Ideal.Itsr

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Generic: reindexing, uniform draws -/

section Generic

variable {ι κ D D' V : Type} {G : OracleSpec ι} {hspec : OracleSpec κ}

/-- Reindexing the secrets keeps every `predR` count. -/
theorem reidx_predR (f : D → D') (pg : ι → Bool) (ph : κ → Bool) {α : Type}
    (X : OracleComp (RSpec G D V hspec) α) (m : ℕ)
    (h : IsQueryBoundP X (fun t => predR (D := D) pg ph t = true) m) :
    IsQueryBoundP (simulateQ (reidx (V := V) (gspec := G) (hspec := hspec) f) X)
      (fun t => predR (D := D') pg ph t = true) m := by
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with k | x | d | q <;> exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with k | x | d | q
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' => by simp [predR] at h'
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' => (ht (by simpa [predR] using h')).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' => by simp [predR] at h'
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' => (ht (by simpa [predR] using h')).elim

theorem liftR_np (p : ℕ ⊕ (ι ⊕ (D ⊕ κ)) → Prop) [DecidablePred p] (hu : ∀ n, ¬ p (.inl n))
    {β : Type} (ob : ProbComp β) :
    IsQueryBoundP (liftM ob : OracleComp (RSpec G D V hspec) β) p 0 :=
  IsQueryBoundP.of_imp (fun t ht => by
      rcases t with n | t
      · exact absurd ht (hu n)
      · rfl)
    (isQueryBoundP_liftM_isRight (hs := G + ((D →ₒ V) + hspec)) ob)

end Generic

/-! ## Steps of the open port program -/

section Steps

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]

variable (optRand : PublicKeyCore prims.core → ProbComp prims.Y) (n : ℕ)
  (p : (MUOSpecP prims n).Domain → Prop) [DecidablePred p]

theorem unifStepMU (hu : ∀ k, ¬ p (.inl k)) (pks : List (PublicKeyCore prims.core)) (k : ℕ)
    (s : MULog vp prims × MsgCache prims n) :
    IsQueryBoundP ((implLP optRand n pks (.inl k)).run s) p 0 := by
  simp only [implLP, QueryImpl.liftTarget_apply, StateT.run_monadLift]
  exact isQueryBoundP_bind_zero _ _
    (liftR_np p hu (liftM (unifSpec.query k) : ProbComp _)) fun x => isQueryBoundP_pure _ (x, s) _

theorem portStepMU (pks : List (PublicKeyCore prims.core)) (q : St × Blk)
    (s : MULog vp prims × MsgCache prims n) (c : ℕ)
    (h : IsQueryBoundP (liftM ((MUOSpecP prims n).query (.inr (.inl (.inr q)))) :
      OracleComp (MUOSpecP prims n) St) p c) :
    IsQueryBoundP ((implLP optRand n pks (.inr (.inl q))).run s) p c := by
  show IsQueryBoundP ((liftM ((MUOSpecP prims n).query (.inr (.inl (.inr q)))) :
    StateT (MULog vp prims × MsgCache prims n) (OracleComp (MUOSpecP prims n)) St).run s) _ _
  rw [StateT.run_monadLift]
  exact (isQueryBoundP_bind (m := 0) h fun x _ => isQueryBoundP_pure _ (x, s) _).mono (by omega)

theorem itsrRLP_bound (c₁ : ℕ)
    (htg : ∀ x : ItsrIn prims, IsQueryBoundP (liftM ((MUOSpecP prims n).query (.inr (.inl (.inl x)))) :
      OracleComp (MUOSpecP prims n) prims.Y) p c₁)
    (j : ℕ) (pk : PublicKeyCore prims.core) (d : prims.Y × List Byte) (c : MsgCache prims n) :
    IsQueryBoundP ((itsrRLP n j pk d).run c) p c₁ := by
  unfold itsrRLP
  split
  · rename_i h
    simp only [StateT.run_mk]
    cases c (⟨j, h⟩, d) with
    | some r => exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
    | none =>
      exact (isQueryBoundP_bind (m := 0) (htg _) fun r _ => isQueryBoundP_pure _ _ _).mono
        (by omega)
  · simp only [StateT.run_pure]
    exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

theorem sigLP_bound (hu : ∀ k, ¬ p (.inl k)) (c₁ c₂ : ℕ)
    (htg : ∀ x : ItsrIn prims, IsQueryBoundP (liftM ((MUOSpecP prims n).query (.inr (.inl (.inl x)))) :
      OracleComp (MUOSpecP prims n) prims.Y) p c₁)
    (hs : ∀ (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core) (R : prims.Y),
      IsQueryBoundP (openSignMUP (vp := vp) n j msg pk R) p c₂)
    (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte) (c : MsgCache prims n) :
    IsQueryBoundP ((sigLP optRand n pks im).run c) p (c₁ + c₂) := by
  unfold sigLP
  split
  · rename_i pk _
    split
    · rename_i h
      simp only [StateT.run_map, StateT.run_bind, StateT.run_monadLift, monadLift_self]
      rw [isQueryBoundP_map_iff]
      simp only [bind_assoc, pure_bind]
      exact (isQueryBoundP_bind (liftR_np p hu _) fun a _ =>
        isQueryBoundP_bind (itsrRLP_bound n p c₁ htg _ pk _ c) fun r _ =>
          isQueryBoundP_bind (m := 0) (hs _ _ pk _) fun _ _ =>
            isQueryBoundP_pure _ _ _).mono (by omega)
    · simp only [StateT.run_pure]
      exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  · simp only [StateT.run_pure]
    exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)

theorem signStepMU (hu : ∀ k, ¬ p (.inl k)) (c₁ c₂ : ℕ)
    (htg : ∀ x : ItsrIn prims, IsQueryBoundP (liftM ((MUOSpecP prims n).query (.inr (.inl (.inl x)))) :
      OracleComp (MUOSpecP prims n) prims.Y) p c₁)
    (hs : ∀ (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core) (R : prims.Y),
      IsQueryBoundP (openSignMUP (vp := vp) n j msg pk R) p c₂)
    (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte)
    (s : MULog vp prims × MsgCache prims n) :
    IsQueryBoundP ((implLP optRand n pks (.inr (.inr im))).run s) p (c₁ + c₂) := by
  show IsQueryBoundP ((sigLP optRand n pks im).run s.2 >>= fun x =>
    pure (x.1, (s.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
      Option (GeneralScheme.SignatureCore vp prims.core))], x.2))) _ _
  exact (isQueryBoundP_bind (m := 0) (sigLP_bound optRand n p hu c₁ c₂ htg hs pks im s.2)
    fun _ _ => isQueryBoundP_pure _ _ _).mono (by omega)

/-- A long signing request (on a message of more than `ℓ` bytes) is not counted; for a signing
request on at most `ℓ` bytes, the step bound may use that. -/
theorem signStepMU_le (hu : ∀ k, ¬ p (.inl k)) (ℓ : ℕ)
    (htg : ∀ x : ItsrIn prims, x.2.2.length ≤ ℓ →
      IsQueryBoundP (liftM ((MUOSpecP prims n).query (.inr (.inl (.inl x)))) :
        OracleComp (MUOSpecP prims n) prims.Y) p 0)
    (hs : ∀ (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core) (R : prims.Y),
      msg.length ≤ ℓ → IsQueryBoundP (openSignMUP (vp := vp) n j msg pk R) p 0)
    (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte) (him : im.2.length ≤ ℓ)
    (s : MULog vp prims × MsgCache prims n) :
    IsQueryBoundP ((implLP optRand n pks (.inr (.inr im))).run s) p 0 := by
  show IsQueryBoundP ((sigLP optRand n pks im).run s.2 >>= fun x =>
    pure (x.1, (s.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
      Option (GeneralScheme.SignatureCore vp prims.core))], x.2))) _ _
  refine isQueryBoundP_bind_zero _ _ ?_ fun _ => isQueryBoundP_pure _ _ _
  unfold sigLP
  split
  · rename_i pk _
    split
    · rename_i h
      simp only [StateT.run_map, StateT.run_bind, StateT.run_monadLift, monadLift_self]
      rw [isQueryBoundP_map_iff]
      simp only [bind_assoc, pure_bind]
      refine isQueryBoundP_bind_zero _ _ (liftR_np p hu _) fun a => ?_
      refine isQueryBoundP_bind_zero _ _ ?_ fun r =>
        isQueryBoundP_bind_zero _ _ (hs _ _ pk _ him) fun _ => isQueryBoundP_pure _ _ _
      unfold itsrRLP
      split
      · rename_i h'
        simp only [StateT.run_mk]
        cases s.2 (⟨im.1, h'⟩, (a, im.2)) with
        | some r => exact isQueryBoundP_pure _ _ _
        | none => exact isQueryBoundP_bind_zero _ _ (htg _ him) fun r => isQueryBoundP_pure _ _ _
      · rename_i h''
        exact absurd h h''
    · simp only [StateT.run_pure]
      exact isQueryBoundP_pure _ _ _
  · simp only [StateT.run_pure]
    exact isQueryBoundP_pure _ _ _

/-- Queries of the port program from those of one key generation and of the forger's run. -/
theorem itsrOpenMUP_bound (pg : (gI prims).Domain → Bool)
    (ph : PublicHashQuery prims.PkSeed prims.AdrsKey prims.Y → Bool) (pkSeedDist : ProbComp prims.PkSeed)
    (mainP : MUPortProg vp prims) (a b : ℕ)
    (hk : ∀ pkSeed, IsQueryBoundP (Lazy.openKeygen prims (gI prims) pkSeed)
      (fun t => predR (D := SecIdx) pg ph t = true) a)
    (hrun : ∀ pks, IsQueryBoundP ((simulateQ (implLP optRand n pks) (mainP pks)).run ([], ∅))
      (fun t => predR (D := MUSecIdx n) pg ph t = true) b) :
    IsQueryBoundP (itsrOpenMUP optRand n pkSeedDist mainP)
      (fun t => predR (D := MUSecIdx n) pg ph t = true) (n * a + b) := by
  have hkeys : ∀ seeds (js : List (Fin n)), IsQueryBoundP (keysLP (vp := vp) n seeds js)
      (fun t => predR (D := MUSecIdx n) pg ph t = true) (js.length * a) := by
    intro seeds js
    induction js with
    | nil => exact isQueryBoundP_pure _ _ _
    | cons j js ih =>
      refine (isQueryBoundP_bind (reidx_predR _ pg ph _ a (hk _)) fun root _ =>
        isQueryBoundP_bind (m := 0) ih fun rest _ => isQueryBoundP_pure _ _ _).mono ?_
      rw [List.length_cons, Nat.succ_mul]
      omega
  unfold itsrOpenMUP
  refine (isQueryBoundP_bind (liftR_np (fun t => predR (D := MUSecIdx n) pg ph t = true)
      (fun k => by simp [predR]) _) fun seeds _ =>
    isQueryBoundP_bind (hkeys seeds _) fun pks _ =>
      isQueryBoundP_bind (m := 0) (hrun pks) fun z _ => isQueryBoundP_pure _ _ _).mono ?_
  rw [List.length_finRange]
  omega

theorem candL_msg (pks : List (PublicKeyCore prims.core)) (z : MUOut vp prims) :
    (candL pks z).2.2.2 = z.1.1.2 := by
  unfold candL
  split <;> rfl

theorem itsrOpenMUP_out {ℓ : ℕ} (pkSeedDist : ProbComp prims.PkSeed) (mainP : MUPortProg vp prims)
    (hout : ∀ pks, ∀ z ∈ support (mainP pks), z.1.2.length ≤ ℓ)
    (z : prims.Y × ItsrIn prims) (hz : z ∈ support (itsrOpenMUP optRand n pkSeedDist mainP)) :
    z.2.2.2.length ≤ ℓ := by
  unfold itsrOpenMUP at hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
  obtain ⟨seeds, _, pks, _, w, hw, rfl⟩ := hz
  have hw' : w.1 ∈ support ((simulateQ (implLP optRand n pks) (mainP pks)).run' ([], ∅)) := by
    rw [StateT.run'_eq, support_map]
    exact ⟨w, hw, rfl⟩
  rw [candL_msg]
  exact hout _ _ (support_simulateQ_run'_subset _ _ _ hw')

end Steps

/-! ## The counts of the open program of the realiser -/

section Counts

variable (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16))
  (n : ℕ) {qf qs ℓ : ℕ}

/-- The typed port forger inside the realiser. -/
noncomputable abbrev mainA : MUPortProg Link.vp P₀ := typedPMU codec₀ S.main

/-- The open program inside the realiser. -/
noncomputable abbrev openMUA : OracleComp (MUOSpecP P₀ n) (Bytes 16 × X128) :=
  itsrOpenMUP (prims := P₀) (oR₀ oR) n d (mainA S)

theorem itsrMUA_eq : itsrMUA S oR d n = simulateQ outerImpl (lazyRes (openMUA S oR d n)) := rfl

/-- The typed counts from the byte-level ones. -/
theorem typedMU_port
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf) :
    ∀ pks, IsQueryBoundP (mainA S pks)
      (fun i => isPortQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) i = true) qf :=
  fun pks => typedPMU_bound (prims := P₀) codec₀ (fun i => isPortQMU (S := List Byte) i)
    (fun i => isPortQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) i)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) S.main pks qf (hqf _)

theorem typedMU_sign
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    ∀ pks, IsQueryBoundP (mainA S pks)
      (fun i => isSignQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) i = true) qs :=
  fun pks => typedPMU_bound (prims := P₀) codec₀ (fun i => isSignQMU (S := List Byte) i)
    (fun i => isSignQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) i)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) S.main pks qs (hqs _)

theorem typedMU_long
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0) :
    ∀ pks, IsQueryBoundP (mainA S pks)
      (fun i => isLongQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) ℓ i = true) 0 :=
  fun pks => typedPMU_bound (prims := P₀) codec₀ (fun i => isLongQMU (S := List Byte) ℓ i)
    (fun i => isLongQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) ℓ i)
    (fun _ _ _ => ⟨rfl, rfl, rfl⟩) S.main pks 0 (hlong _)

theorem typedMU_out (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ) :
    ∀ pks, ∀ z ∈ support (mainA S pks), z.1.2.length ≤ ℓ := by
  intro pks z hz
  obtain ⟨out, hout', he⟩ := typedPMU_out (prims := P₀) codec₀ S.main pks z hz
  rw [he]
  exact hout _ out hout'

/-- One query of the port program, counted. -/
theorem qM_one (q : (MUOSpecP P₀ n).Domain → Prop) [DecidablePred q] (t : (MUOSpecP P₀ n).Domain) :
    IsQueryBoundP (liftM ((MUOSpecP P₀ n).query t) : OracleComp (MUOSpecP P₀ n) _) q 1 :=
  (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos

/-- One query of the port program, not counted. -/
theorem qM_np {q : (MUOSpecP P₀ n).Domain → Prop} [DecidablePred q] {t : (MUOSpecP P₀ n).Domain}
    (ht : ¬ q t) :
    IsQueryBoundP (liftM ((MUOSpecP P₀ n).query t) : OracleComp (MUOSpecP P₀ n) _) q 0 :=
  (isQueryBoundP_query_iff _ _ _).2 fun h => absurd h ht

/-- The counted predicate of the open program, from a predicate on game queries and one on hash
queries. -/
abbrev pM (pg : GI → Bool) (ph : PublicHashQuery core₀.PkSeed core₀.AdrsKey core₀.Y → Bool) :
    (MUOSpecP P₀ n).Domain → Prop :=
  fun t => predR (D := MUSecIdx n) pg ph t = true

/-- Its single-user counterpart. -/
abbrev p₁ (pg : GI → Bool) (ph : PublicHashQuery core₀.PkSeed core₀.AdrsKey core₀.Y → Bool) :
    IdxI P₀ → Prop :=
  fun t => predR (D := SecIdx) pg ph t = true

theorem pM_unif (pg : GI → Bool) (ph : PublicHashQuery core₀.PkSeed core₀.AdrsKey core₀.Y → Bool)
    (k : ℕ) : ¬ pM n pg ph (.inl k) := by
  simp [pM, predR]

/-- Port queries: at most `qf`. -/
theorem openMUA_port
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf) :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun x : GI => x.isRight) (fun _ => false)) qf := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + qf)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun x : GI => x.isRight) (fun _ => false) d (mainA S) 0 qf
    (fun pkSeed => ?_) (fun pks => ?_)
  · exact np_openKeygen _ pkSeed (fun _ => by simp [predR]) fun key xs _ => by simp [predR]
  · refine IsQueryBoundP.simulateQ_run_of_step (typedMU_port S hqf pks) (fun t ht s => ?_)
      (fun t ht s => ?_) _
    · rcases t with k | q | im
      · simp [isPortQMU] at ht
      · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun x : GI => x.isRight) (fun _ => false)) pks q s 1
          (qM_one n _ _)
      · simp [isPortQMU] at ht
    · rcases t with k | q | im
      · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
      · exact absurd rfl ht
      · exact signStepMU (prims := P₀) (oR₀ oR) n (pM n (fun x : GI => x.isRight) (fun _ => false))
          (pM_unif n _ _) 0 0 (fun x => qM_np n (by simp [pM, predR]))
          (fun j msg pk R => reidx_predR _ _ _ _ 0
            (np_openSign (p₁ (fun x : GI => x.isRight) (fun _ => false)) msg pk.pkSeed pk.pkRoot R
              (fun _ => by simp [p₁, predR]) (fun key xs _ => by simp [p₁, predR])
              (by simp [p₁, predR]))) pks im s

/-- Target queries: at most `qs`. -/
theorem openMUA_tgt
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun x : GI => x.isLeft) (fun _ => false)) qs := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + qs)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun x : GI => x.isLeft) (fun _ => false) d (mainA S) 0 qs
    (fun pkSeed => ?_) (fun pks => ?_)
  · exact np_openKeygen _ pkSeed (fun _ => by simp [predR]) fun key xs _ => by simp [predR]
  · refine IsQueryBoundP.simulateQ_run_of_step (typedMU_sign S hqs pks) (fun t ht s => ?_)
      (fun t ht s => ?_) _
    · rcases t with k | q | im
      · simp [isSignQMU] at ht
      · simp [isSignQMU] at ht
      · exact (signStepMU (prims := P₀) (oR₀ oR) n (pM n (fun x : GI => x.isLeft) (fun _ => false))
          (pM_unif n _ _) 1 0 (fun x => qM_one n _ _)
          (fun j msg pk R => reidx_predR _ _ _ _ 0
            (np_openSign (p₁ (fun x : GI => x.isLeft) (fun _ => false)) msg pk.pkSeed pk.pkRoot R
              (fun _ => by simp [p₁, predR]) (fun key xs _ => by simp [p₁, predR])
              (by simp [p₁, predR]))) pks im s).mono (le_of_eq rfl)
    · rcases t with k | q | im
      · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
      · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun x : GI => x.isLeft) (fun _ => false)) pks q s 0
          (qM_np n (by simp [pM, predR]))
      · exact absurd rfl ht

theorem openKeygen_hash (pkSeed : Bytes 16) :
    IsQueryBoundP (Lazy.openKeygen P₀ (gI P₀) pkSeed) (p₁ (fun _ : GI => false) (fun _ => true))
      (Lazy.keygenHashes Link.vp) := by
  have h0 := Lazy.openKeygen_kindBound (prims := P₀) (gspec := gI P₀) .hash pkSeed
  have h1 : Lazy.keygenB Link.vp (Lazy.ind .hash .sec) (Lazy.ind .hash .hash) ≤
      Lazy.keygenHashes Link.vp := by
    simpa [Lazy.ind] using Lazy.keygenB_hash (vp := Link.vp)
  exact (IsQueryBoundP.of_imp (fun t ht => conv_hash t ht) h0).mono h1

theorem openSign_hash (msg : List Byte) (pkSeed root R : Bytes 16) :
    IsQueryBoundP (Lazy.openSign P₀ (gI P₀) msg pkSeed root R)
      (p₁ (fun _ : GI => false) (fun _ => true)) (Lazy.signHashes Link.vp) := by
  have h0 := Lazy.openSign_kindBound (prims := P₀) (gspec := gI P₀) .hash msg pkSeed root R
  have h1 : Lazy.signB Link.vp (Lazy.ind .hash .sec) (Lazy.ind .hash .hash) ≤
      Lazy.signHashes Link.vp := by
    simpa [Lazy.ind] using Lazy.signB_hash (vp := Link.vp)
  exact (IsQueryBoundP.of_imp (fun t ht => conv_hash t ht) h0).mono h1

/-- Hash queries: at most `n·keygenHashes + qs·signHashes`. -/
theorem openMUA_hash
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun _ : GI => false) (fun _ => true))
      (n * Lazy.keygenHashes Link.vp + qs * Lazy.signHashes Link.vp) := by
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun _ : GI => false) (fun _ => true) d (mainA S)
    (Lazy.keygenHashes Link.vp) (qs * Lazy.signHashes Link.vp) openKeygen_hash (fun pks => ?_)
  refine IsQueryBoundP.simulateQ_run_of_step_le (typedMU_sign S hqs pks) (fun t ht s => ?_)
    (fun t ht s => ?_) _
  · rcases t with k | q | im
    · simp [isSignQMU] at ht
    · simp [isSignQMU] at ht
    · exact (signStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) (fun _ => true))
        (pM_unif n _ _) 0 (Lazy.signHashes Link.vp) (fun x => qM_np n (by simp [pM, predR]))
        (fun j msg pk R => reidx_predR _ _ _ _ _ (openSign_hash msg pk.pkSeed pk.pkRoot R))
        pks im s).mono (le_of_eq (Nat.zero_add _))
  · rcases t with k | q | im
    · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
    · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) (fun _ => true)) pks q s 0
        (qM_np n (by simp [pM, predR]))
    · exact absurd rfl ht

/-- `H_msg` queries: at most `qs`. -/
theorem openMUA_hm
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun _ : GI => false) isHm) qs := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + qs)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun _ : GI => false) isHm d (mainA S) 0 qs
    (fun pkSeed => ?_) (fun pks => ?_)
  · exact np_openKeygen _ pkSeed (fun _ => by simp [predR]) fun key xs _ => by simp [predR, isHm]
  · refine IsQueryBoundP.simulateQ_run_of_step (typedMU_sign S hqs pks) (fun t ht s => ?_)
      (fun t ht s => ?_) _
    · rcases t with k | q | im
      · simp [isSignQMU] at ht
      · simp [isSignQMU] at ht
      · exact (signStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) isHm) (pM_unif n _ _) 0 1
          (fun x => qM_np n (by simp [pM, predR]))
          (fun j msg pk R => reidx_predR _ _ _ _ 1
            (openSign_one (p₁ (fun _ : GI => false) isHm) msg pk.pkSeed pk.pkRoot R
              (fun _ => by simp [p₁, predR]) (fun key xs _ => by simp [p₁, predR, isHm])))
          pks im s).mono (le_of_eq (Nat.zero_add _))
    · rcases t with k | q | im
      · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
      · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) isHm) pks q s 0
          (qM_np n (by simp [pM, predR]))
      · exact absurd rfl ht

theorem hkW (b : Adrs) : decide (key9 (P₀.adrsToKey (wotsPkAdrs b)) ≠ 0) = true :=
  decide_eq_true (key9_wotsPk b)

theorem hkR (b : Adrs) : decide (key9 (P₀.adrsToKey (forsPkAdrs b)) ≠ 0) = true :=
  decide_eq_true (key9_forsPk b)

theorem openKeygen_badKey (pkSeed : Bytes 16) :
    IsQueryBoundP (Lazy.openKeygen P₀ (gI P₀) pkSeed) (p₁ (fun _ : GI => false) badKeyH) 0 :=
  npA_openKeygen (p₁ (fun _ : GI => false) badKeyH) pkSeed (fun _ => by simp [p₁, predR]) (fun key x => by simp [p₁, predR, badKeyH])
    (fun key l r => by simp [p₁, predR, badKeyH])
    (fun b xs _ => by
      simp only [p₁, predR, badKeyH, hkW b, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        not_false_eq_true])

theorem openSign_badKey (msg : List Byte) (pkSeed root R : Bytes 16) :
    IsQueryBoundP (Lazy.openSign P₀ (gI P₀) msg pkSeed root R)
      (p₁ (fun _ : GI => false) badKeyH) 0 :=
  npA_openSign (p₁ (fun _ : GI => false) badKeyH) pkSeed (fun _ => by simp [p₁, predR]) (fun key x => by simp [p₁, predR, badKeyH])
    (fun key l r => by simp [p₁, predR, badKeyH])
    (fun b xs _ => by
      simp only [p₁, predR, badKeyH, hkW b, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        not_false_eq_true])
    (fun b xs _ => by
      simp only [p₁, predR, badKeyH, hkR b, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        not_false_eq_true]) msg root R 0
    ((isQueryBoundP_query_iff _ _ _).2 fun h => by simp [p₁, predR, badKeyH] at h)

/-- No `Thash` query at other than one or two values whose key has byte 9 zero. -/
theorem openMUA_badKey :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun _ : GI => false) badKeyH) 0 := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + 0)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun _ : GI => false) badKeyH d (mainA S) 0 0
    openKeygen_badKey (fun pks => ?_)
  refine qb_simulateQ_run_zero (p := fun _ => False) (fun t _ s => ?_) (isQueryBoundP_false _ _) _
  rcases t with k | q | im
  · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
  · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) badKeyH) pks q s 0
      (qM_np n (by simp [pM, predR]))
  · exact signStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) badKeyH) (pM_unif n _ _) 0 0
      (fun x => qM_np n (by simp [pM, predR]))
      (fun j msg pk R => reidx_predR _ _ _ _ 0 (openSign_badKey msg pk.pkSeed pk.pkRoot R))
      pks im s

theorem thIdx_notBad (ℓ : ℕ) (pk : Bytes 16) (key : Bytes 22) (xs : List (Bytes 16))
    (h : OkLen Link.vp xs) :
    ¬ p₁ (fun _ : GI => false) (badH thMax ℓ) (thIdx P₀ GI pk key xs) := by
  have := okLen_le xs h
  simp only [p₁, predR, badH, decide_eq_true_eq, not_lt]
  exact this

/-- No `Thash` query on more than `thMax` values, no `H_msg` query on more than `ℓ` bytes. -/
theorem openMUA_bad
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0) :
    IsQueryBoundP (openMUA S oR d n) (pM n (fun _ : GI => false) (badH thMax ℓ)) 0 := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + 0)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (fun _ : GI => false) (badH thMax ℓ) d (mainA S) 0 0
    (fun pkSeed => np_openKeygen _ pkSeed (fun _ => by simp [predR])
      fun key xs hx => thIdx_notBad ℓ _ _ _ hx) (fun pks => ?_)
  refine qb_simulateQ_run_zero
    (p := fun i => isLongQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) ℓ i = true)
    (fun t ht s => ?_) (typedMU_long S hlong pks) _
  rcases t with k | q | im
  · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
  · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) (badH thMax ℓ)) pks q s 0
      (qM_np n (by simp [pM, predR]))
  · have hm : im.2.length ≤ ℓ := by
      simp only [isLongQMU, decide_eq_true_eq, not_lt] at ht
      exact ht
    exact signStepMU_le (prims := P₀) (oR₀ oR) n (pM n (fun _ : GI => false) (badH thMax ℓ)) (pM_unif n _ _) ℓ
      (fun x _ => qM_np n (by simp [pM, predR]))
      (fun j msg pk R hmsg => reidx_predR _ _ _ _ 0
        (np_openSign (p₁ (fun _ : GI => false) (badH thMax ℓ)) msg pk.pkSeed pk.pkRoot R
          (fun _ => by simp [p₁, predR]) (fun key xs hx => thIdx_notBad ℓ _ _ _ hx)
          (by simp only [p₁, predR, badH, decide_eq_true_eq, not_lt]; exact hmsg)))
      pks im hm s

/-- No target query on a message of more than `ℓ` bytes. -/
theorem openMUA_longTgt
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0) :
    IsQueryBoundP (openMUA S oR d n) (pM n (longTgt ℓ) (fun _ => false)) 0 := by
  refine (?_ : IsQueryBoundP _ _ (n * 0 + 0)).mono (by omega)
  refine itsrOpenMUP_bound (prims := P₀) (oR₀ oR) n (longTgt ℓ) (fun _ => false) d (mainA S) 0 0
    (fun pkSeed => np_openKeygen _ pkSeed (fun _ => by simp [predR])
      fun key xs _ => by simp [predR]) (fun pks => ?_)
  refine qb_simulateQ_run_zero
    (p := fun i => isLongQMU (S := GeneralScheme.SignatureCore Link.vp P₀.core) ℓ i = true)
    (fun t ht s => ?_) (typedMU_long S hlong pks) _
  rcases t with k | q | im
  · exact unifStepMU (prims := P₀) (oR₀ oR) n _ (pM_unif n _ _) pks k s
  · exact portStepMU (prims := P₀) (oR₀ oR) n (pM n (longTgt ℓ) (fun _ => false)) pks q s 0
      (qM_np n (by simp [pM, predR, longTgt]))
  · have hm : im.2.length ≤ ℓ := by
      simp only [isLongQMU, decide_eq_true_eq, not_lt] at ht
      exact ht
    exact signStepMU_le (prims := P₀) (oR₀ oR) n (pM n (longTgt ℓ) (fun _ => false)) (pM_unif n _ _) ℓ
      (fun x hx => qM_np n (by
        simp only [pM, predR, longTgt, decide_eq_true_eq, not_lt]
        exact hx))
      (fun j msg pk R hmsg => reidx_predR _ _ _ _ 0
        (np_openSign (p₁ (longTgt ℓ) (fun _ => false)) msg pk.pkSeed pk.pkRoot R
          (fun _ => by simp [p₁, predR]) (fun key xs _ => by simp [p₁, predR])
          (by simp [p₁, predR]))) pks im hm s
end Counts

/-! ## The counts of the realiser -/

section Realiser

variable (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16))
  (n : ℕ) {qf qs ℓ : ℕ}

/-- The number of chain queries of the `n`-user realiser: `n` key generations, and per signing
query (over all users) one signature and one more chain for the second `H_msg` chain. -/
def itsrQcMU (n qs : ℕ) : ℕ := n * Lazy.keygenHashes Link.vp + qs * Lazy.signHashes Link.vp + qs

theorem itsrQcMU_eq (n qs : ℕ) : itsrQcMU n qs = n * 269824 + qs * 2007386 := by
  unfold itsrQcMU
  rw [keygenHashes_128s, signHashes_128s]
  ring

theorem itsrQcMU_one (qs : ℕ) : itsrQcMU 1 qs = itsrQc qs := by
  unfold itsrQcMU itsrQc
  ring

/-- **Raw compression queries: at most `qf`.** -/
theorem itsrMUA_raw
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf) :
    IsQueryBoundP (itsrMUA S oR d n)
      (fun i => rawB (X := X128) (fun _ : St × Blk => true) i = true) qf := by
  have h2 := lazyRes_predR _ _ _ _ (openMUA_port S oR d n hqf)
  rw [itsrMUA_eq]
  refine IsQueryBoundP.simulateQ_of_step h2 (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with k | (x | q) | u | h
    · simp [predR] at ht
    · simp [predR] at ht
    · exact qA_one _ _
    · simp [predR] at ht
    · simp [predR] at ht
  · rcases t with k | (x | q) | u | h
    · exact qA_np (by simp [rawB])
    · exact qA_np (by simp [rawB])
    · simp [predR] at ht
    · exact liftA_np (fun n => by simp [rawB]) _
    · exact hashCh_np (fun bs => by simp [rawB]) h

/-- Raw compression queries with block `cB`: at most `qf`. -/
theorem itsrMUA_rawP
    (hqf : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isPortQMU (S := List Byte) i = true) qf) :
    IsQueryBoundP (itsrMUA S oR d n)
      (fun i => rawB (X := X128) (fun t : St × Blk => P128 t.2) i = true) qf :=
  IsQueryBoundP.of_imp (fun t ht => by
    rcases t with k | ((q | bs) | x) <;> simp_all [rawB]) (itsrMUA_raw S oR d n hqf)

/-- **Target queries: at most `qs`** (the signing queries of all `n` users together). -/
theorem itsrMUA_tgt
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (itsrMUA S oR d n)
      (fun i => isTgtF (St := St) (Blk := Blk) (X := X128) i = true) qs := by
  have h2 := lazyRes_predR _ _ _ _ (openMUA_tgt S oR d n hqs)
  rw [itsrMUA_eq]
  refine IsQueryBoundP.simulateQ_of_step h2 (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with k | (x | q) | u | h
    · simp [predR] at ht
    · exact qA_one _ _
    · simp [predR] at ht
    · simp [predR] at ht
    · simp [predR] at ht
  · rcases t with k | (x | q) | u | h
    · exact qA_np (by simp [isTgtF])
    · simp [predR] at ht
    · exact qA_np (by simp [isTgtF])
    · exact liftA_np (fun n => by simp [isTgtF]) _
    · exact hashCh_np (fun bs => by simp [isTgtF]) h

/-- **Chain queries: at most `itsrQcMU n qs = n·keygenHashes + qs·signHashes + qs`.** -/
theorem itsrMUA_chain
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (itsrMUA S oR d n)
      (fun i => chB (St := St) (X := X128) (fun _ : List Blk => true) i = true) (itsrQcMU n qs) := by
  have := qb_simulateQ_classes (p₀ := fun _ => False)
    (p₁ := fun t => pHash t = true) (p₂ := fun t => pHm t = true)
    (p₃ := fun _ => False)
    (q := fun i => chB (St := St) (X := X128) (fun _ : List Blk => true) i = true)
    (impl := outerImpl) 1 1 0 (fun t _ => ?_) (isQueryBoundP_false _ _)
    (lazyRes_predR _ _ _ _ (openMUA_hash S oR d n hqs))
    (lazyRes_predR _ _ _ _ (openMUA_hm S oR d n hqs)) (isQueryBoundP_false _ 0)
  · rw [itsrMUA_eq]
    exact this.mono (by unfold itsrQcMU; omega)
  · rcases t with k | (x | q) | u | (⟨pk, a, xs⟩ | ⟨R, pk, root, M⟩)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (liftA_np (fun n => by simp [chB]) _).mono (Nat.zero_le _)
    · exact (hashCh_thash _ pk a xs 1 (qA_one _ _)).mono (by simp [pHash, pHm, predR, isHm])
    · exact (hashCh_hmsg _ R pk root M).mono (by simp [pHash, pHm, predR, isHm])

/-- **Chain queries whose second block is `cB`: at most `2·qs`.** -/
theorem itsrMUA_chainP
    (hqs : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isSignQMU (S := List Byte) i = true) qs) :
    IsQueryBoundP (itsrMUA S oR d n)
      (fun i => chB (St := St) (X := X128) (secondP P128) i = true) (2 * qs) := by
  have := qb_simulateQ_classes
    (p₀ := fun t => pBadKey t = true) (p₁ := fun t => pHm t = true)
    (p₂ := fun _ => False) (p₃ := fun _ => False)
    (q := fun i => chB (St := St) (X := X128) (secondP P128) i = true)
    (impl := outerImpl) 2 0 0 (fun t ht => ?_) (lazyRes_predR _ _ _ _ (openMUA_badKey S oR d n))
    (lazyRes_predR _ _ _ _ (openMUA_hm S oR d n hqs)) (isQueryBoundP_false _ 0)
    (isQueryBoundP_false _ 0)
  · rw [itsrMUA_eq]
    exact this.mono (by omega)
  · rcases t with k | (x | q) | u | (⟨pk, a, xs⟩ | ⟨R, pk, root, M⟩)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (qA_np (by simp [chB])).mono (Nat.zero_le _)
    · exact (liftA_np (fun n => by simp [chB]) _).mono (Nat.zero_le _)
    · have hb : badKeyH (.thash pk a xs) = false := by
        have h' : ¬ badKeyH (.thash pk a xs) = true := ht
        simpa using h'
      exact (hashCh_thash _ pk a xs 0 (qA_np (by simp [chB, thBlocks_secondP pk a xs hb]))).mono
        (Nat.zero_le _)
    · exact (hashCh_hmsg _ R pk root M).mono (by simp [pHm, predR, isHm])

/-- **Every chain query has at most `itsrLc ℓ` blocks.** -/
theorem itsrMUA_chainLen
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0) :
    AllQueriesSatisfy (itsrMUA S oR d n)
      (chOK (St := St) (X := X128) fun bs : List Blk => bs.length ≤ itsrLc ℓ) := by
  classical
  rw [itsrMUA_eq]
  refine AllQueriesSatisfy.simulateQ (lazyRes_predR_all _ _ _ (openMUA_bad S oR d n hlong))
    fun t ht => ?_
  rcases t with k | (x | q) | u | (⟨pk, a, xs⟩ | ⟨R, pk, root, M⟩)
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · rw [← isQueryBoundP_zero_iff]
    exact liftA_np (fun n => by simp [chOK]) _
  · have hx : xs.length ≤ thMax := by simpa [predR, badH] using ht
    show AllQueriesSatisfy (out16 <$> chQ (thBlocks pk a xs)) _
    rw [← isQueryBoundP_zero_iff, isQueryBoundP_map_iff, isQueryBoundP_zero_iff]
    refine (allQueriesSatisfy_query_iff _ _).2 ?_
    refine (le_of_eq (thBlocks_length pk a xs)).trans ?_
    exact le_trans (thashCost_mono hx) (le_max_left _ _)
  · have hM : M.length ≤ ℓ := by simpa [predR, badH] using ht
    show AllQueriesSatisfy (do
      let s ← chQ (iblocksH R pk root M)
      let s' ← chQ (oblocksH R pk s)
      return dig30 s') _
    refine allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ?_) fun s =>
      allQueriesSatisfy_bind ((allQueriesSatisfy_query_iff _ _).2 ?_) fun s' =>
        allQueriesSatisfy_pure _ _
    · refine (le_of_eq (iblocksH_length R pk root M)).trans ?_
      refine le_trans ?_ (le_max_right _ _)
      have := Nat.div_le_div_right (c := 64) (Nat.add_le_add_right hM 56)
      omega
    · refine (le_of_eq (oblocksH_length R pk s)).trans ?_
      refine le_trans ?_ (le_max_left _ _)
      unfold thashCost
      omega

/-- **Every target query is on a message of at most `ℓ` bytes.** -/
theorem itsrMUA_tgtOK
    (hlong : ∀ pks, IsQueryBoundP (S.main pks) (fun i => isLongQMU (S := List Byte) ℓ i = true) 0) :
    AllQueriesSatisfy (itsrMUA S oR d n) (tgtOKF (St := St) (Blk := Blk) (msgLe ℓ)) := by
  classical
  rw [itsrMUA_eq]
  refine AllQueriesSatisfy.simulateQ (lazyRes_predR_all _ _ _ (openMUA_longTgt S oR d n hlong))
    fun t ht => ?_
  rcases t with k | (x | q) | u | h
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · have hx : x.2.2.length ≤ ℓ := by simpa [predR, longTgt] using ht
    exact (allQueriesSatisfy_query_iff _ _).2 fun k => hx
  · exact (allQueriesSatisfy_query_iff _ _).2 trivial
  · rw [← isQueryBoundP_zero_iff]
    exact liftA_np (fun n => by simp [tgtOKF]) _
  · rw [← isQueryBoundP_zero_iff]
    exact hashCh_np (fun bs => by simp [tgtOKF]) h

/-- **The returned message has at most `ℓ` bytes.** -/
theorem itsrMUA_out (hout : ∀ pks, ∀ z ∈ support (S.main pks), z.1.2.length ≤ ℓ) :
    ∀ kx ∈ support (itsrMUA S oR d n), msgLe ℓ kx := by
  intro kx hkx
  rw [itsrMUA_eq] at hkx
  have h1 := support_simulateQ_subset _ _ hkx
  unfold lazyRes at h1
  have h2 := support_simulateQ_run'_subset _ _ _ h1
  exact itsrOpenMUP_out (oR₀ oR) n d (mainA S) (typedMU_out S hout) kx h2

end Realiser

end Ideal.Realize.ItsrMU
