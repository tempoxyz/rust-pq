import Ideal.Realize.ItsrOpen
import Reduction.MultiUserItsrLazy
import Reduction.MultiUserBytes

/-!
# The open multi-user ITSR program with a compression port

`Reduction.MultiUser.itsrOpenMU n A` runs an `n`-user forger `A` (no compression queries) over
the open interface `ItsrMUSpec prims n` (uniform bits, ITSR target queries, secret reads on
`Fin n × SecIdx`, hash queries). Here the forger has a compression port, threaded through the
game slot `gI prims = Lazy.itsrG prims + hS St Blk` (as `Ideal/Realize/ItsrOpen.lean` does for
one user):

* `MUFSpecP S`: interface of an `n`-user forger with a compression port and signatures of type
  `S` (signing queries `(j, M) ↦ Option S`); `isPortQMU`, `isSignQMU`, `isLongQMU ℓ`: its port
  queries, signing queries, signing queries on messages of more than `ℓ` bytes;
* `itsrOpenMUP n optRand pkSeedDist mainP`: the open `n`-user ITSR program of a typed port
  forger `mainP`;
* **fusion** `itsrOpenMUP_fusion`: answering its port by the table `g` (`portAns g`) gives
  `itsrOpenMU n` at the forger `pks ↦ simulateQ (instImpl g) (mainP pks)`;
* `typedPMU codec mb`: the typed port forger built from a byte-level `n`-user port forger `mb`
  (port variant of `bytesToTypedMU`); `typedPMU_inst`: answering its port by `g` gives
  `bytesToTypedMU` of the byte forger with its port answered by `g`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security

namespace Ideal.Realize.ItsrMU

open Reduction Reduction.Lazy Reduction.MultiUser Ideal.Realize Ideal.Realize.Itsr

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## Forgers against `n` users with a compression port -/

/-- Interface of an `n`-user forger with a compression port: uniform bits, compression queries,
signing queries `(j, M)` answered in `Option S`. -/
abbrev MUFSpecP (S : Type) := unifSpec + (hS St Blk + ((ℕ × List Byte) →ₒ Option S))

/-- A compression query. -/
def isPortQMU {S : Type} : (MUFSpecP S).Domain → Bool
  | .inr (.inl _) => true
  | _ => false

/-- A signing query (to any user). -/
def isSignQMU {S : Type} : (MUFSpecP S).Domain → Bool
  | .inr (.inr _) => true
  | _ => false

/-- A signing query on a message of more than `ℓ` bytes. -/
def isLongQMU {S : Type} (ℓ : ℕ) : (MUFSpecP S).Domain → Bool
  | .inr (.inr im) => decide (ℓ < im.2.length)
  | _ => false

/-! ## Answering the port commutes with reindexing the secrets -/

section Comm

variable {ι κ : Type} {G : OracleSpec ι} {D D' V : Type} {hspec : OracleSpec κ}

theorem portAns_reidx (g : CF St Blk) (f : D → D') {α : Type}
    (X : OracleComp (RSpec (G + hS St Blk) D V hspec) α) :
    simulateQ (portAns g) (simulateQ (reidx f) X) =
      simulateQ (reidx f) (simulateQ (portAns g) X) := by
  refine simulateQ_comm_of_step _ _ _ _ (fun t => ?_) X
  rcases t with n | (x | q) | d | h <;> simp [reidx, portAns]

end Comm

/-! ## The open program -/

section Open

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]

variable (prims) in
/-- Interface of the open `n`-user ITSR port program. -/
abbrev MUOSpecP (n : ℕ) := RSpec (gI prims) (MUSecIdx n) prims.Y (publicHashSpec prims.core)

variable (vp prims) in
/-- A typed `n`-user forger program with compression port. -/
abbrev MUPortProg : Type :=
  List (PublicKeyCore prims.core) →
    OracleComp (MUFSpecP (GeneralScheme.SignatureCore vp prims.core))
      ((ℕ × List Byte) × Option (GeneralScheme.SignatureCore vp prims.core))

/-- Open key generation of user `j` (port program). -/
def openKeygenMUP (n : ℕ) (j : Fin n) (pkSeed : prims.PkSeed) :
    OracleComp (MUOSpecP prims n) prims.Y :=
  simulateQ (reidx (fun d : SecIdx => (j, d))) (Lazy.openKeygen prims (gI prims) pkSeed)

/-- Open signing for user `j` (port program). -/
def openSignMUP (n : ℕ) (j : Fin n) (msg : List Byte) (pk : PublicKeyCore prims.core)
    (R : prims.Y) : OracleComp (MUOSpecP prims n) (GeneralScheme.SignatureCore vp prims.core) :=
  simulateQ (reidx (fun d : SecIdx => (j, d)))
    (Lazy.openSign prims (gI prims) msg pk.pkSeed pk.pkRoot R)

/-- The `n` public keys (port program). -/
def keysLP (n : ℕ) (seeds : List prims.PkSeed) :
    List (Fin n) → OracleComp (MUOSpecP prims n) (List (PublicKeyCore prims.core))
  | [] => pure []
  | j :: js => do
    let root ← openKeygenMUP n j (muSeedAt seeds j)
    let rest ← keysLP n seeds js
    pure (⟨muSeedAt seeds j, root⟩ :: rest)

/-- User `j`'s randomizer (port program; as `itsrRL`). -/
def itsrRLP (n j : ℕ) (pk : PublicKeyCore prims.core) (d : prims.Y × List Byte) :
    StateT (MsgCache prims n) (OracleComp (MUOSpecP prims n)) prims.Y :=
  if h : j < n then StateT.mk fun c =>
    match c (⟨j, h⟩, d) with
    | some r => pure (r, c)
    | none => do
      let r ← (liftM ((MUOSpecP prims n).query (.inr (.inl (.inl (pk.pkSeed, pk.pkRoot, d.2))))) :
        OracleComp (MUOSpecP prims n) prims.Y)
      pure (r, c.cacheQuery (⟨j, h⟩, d) r)
  else pure default

variable (optRand : PublicKeyCore prims.core → ProbComp prims.Y)

/-- The signature the port program returns to the request `(j, M)` (as `sigL`). -/
noncomputable def sigLP (n : ℕ) (pks : List (PublicKeyCore prims.core)) (im : ℕ × List Byte) :
    StateT (MsgCache prims n) (OracleComp (MUOSpecP prims n))
      (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match pks[im.1]? with
  | some pk => if h : im.1 < n then some <$> (do
      let addrnd ← (monadLift (liftM (optRand pk) : OracleComp (MUOSpecP prims n) prims.Y) :
        StateT (MsgCache prims n) (OracleComp (MUOSpecP prims n)) prims.Y)
      let R ← itsrRLP n im.1 pk (addrnd, im.2)
      (monadLift (openSignMUP n ⟨im.1, h⟩ im.2 pk R) : StateT (MsgCache prims n)
        (OracleComp (MUOSpecP prims n)) (GeneralScheme.SignatureCore vp prims.core)))
    else pure none
  | none => pure none

/-- The oracles the port program runs the forger against: sampling forwarded, a compression
query becomes a port query, a signing request is answered as in `implL`. -/
noncomputable def implLP (n : ℕ) (pks : List (PublicKeyCore prims.core)) :
    QueryImpl (MUFSpecP (GeneralScheme.SignatureCore vp prims.core))
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (MUOSpecP prims n)))
  | .inl k => ((QueryImpl.ofLift unifSpec (OracleComp (MUOSpecP prims n))).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (MUOSpecP prims n)))) k
  | .inr (.inl q) => (liftM ((MUOSpecP prims n).query (.inr (.inl (.inr q)))) :
      StateT (MULog vp prims × MsgCache prims n) (OracleComp (MUOSpecP prims n)) St)
  | .inr (.inr im) => StateT.mk fun st : MULog vp prims × MsgCache prims n => do
      let (σ, c) ← (sigLP optRand n pks im).run st.2
      pure (σ, (st.1 ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
        Option (GeneralScheme.SignatureCore vp prims.core))], c))

/-- **The open `n`-user ITSR program of a typed port forger.** -/
noncomputable def itsrOpenMUP (n : ℕ) (pkSeedDist : ProbComp prims.PkSeed)
    (mainP : MUPortProg vp prims) : OracleComp (MUOSpecP prims n) (prims.Y × ItsrIn prims) := do
  let seeds ← (liftM (genList pkSeedDist n) : OracleComp (MUOSpecP prims n) (List prims.PkSeed))
  let pks ← keysLP n seeds (List.finRange n)
  let z ← (simulateQ (implLP optRand n pks) (mainP pks)).run ([], ∅)
  return candL pks (z.1, z.2.1)

/-! ## Fusion -/

theorem portAns_openKeygenMUP (g : CF St Blk) (n : ℕ) (j : Fin n) (pkSeed : prims.PkSeed) :
    simulateQ (portAns g) (openKeygenMUP n j pkSeed) = openKeygenMU n j pkSeed := by
  unfold openKeygenMUP openKeygenMU
  rw [portAns_reidx, portAns_openKeygen]

theorem portAns_openSignMUP (g : CF St Blk) (n : ℕ) (j : Fin n) (msg : List Byte)
    (pk : PublicKeyCore prims.core) (R : prims.Y) :
    simulateQ (portAns g) (openSignMUP (vp := vp) n j msg pk R) = openSignMU n j msg pk R := by
  unfold openSignMUP openSignMU
  rw [portAns_reidx, portAns_openSign]

theorem portAns_keysLP (g : CF St Blk) (n : ℕ) (seeds : List prims.PkSeed) (js : List (Fin n)) :
    simulateQ (portAns g) (keysLP n seeds js) = keysL (vp := vp) n seeds js := by
  induction js with
  | nil => simp [keysLP, keysL]
  | cons j js ih =>
    simp only [keysLP, keysL, simulateQ_bind, simulateQ_pure, portAns_openKeygenMUP, ih]

theorem portAns_itsrRLP (g : CF St Blk) (n j : ℕ) (pk : PublicKeyCore prims.core)
    (d : prims.Y × List Byte) (c : MsgCache prims n) :
    simulateQ (portAns g) ((itsrRLP n j pk d).run c) = (itsrRL n j pk d).run c := by
  unfold itsrRLP itsrRL
  split
  · rename_i h
    simp only [StateT.run_mk]
    cases c (⟨j, h⟩, d) with
    | some r => simp
    | none =>
      simp only [simulateQ_bind, simulateQ_pure]
      rw [simulateQ_spec_query]
      rfl
  · simp

theorem portAns_sigLP (g : CF St Blk) (n : ℕ) (pks : List (PublicKeyCore prims.core))
    (im : ℕ × List Byte) (c : MsgCache prims n) :
    simulateQ (portAns g) ((sigLP optRand n pks im).run c) =
      (sigL (vp := vp) optRand n pks im).run c := by
  unfold sigLP sigL
  rcases pks[im.1]? with _ | pk
  · simp
  · by_cases hj : im.1 < n
    · simp only [hj, ↓reduceDIte, StateT.run_map, StateT.run_bind, simulateQ_map, simulateQ_bind,
        StateT.run_monadLift, monadLift_self, simulateQ_pure, portAns_liftM, portAns_itsrRLP,
        portAns_openSignMUP, bind_assoc, pure_bind]
    · simp [hj]

theorem implLP_step (g : CF St Blk) (n : ℕ) (pks : List (PublicKeyCore prims.core))
    (t : (MUFSpecP (GeneralScheme.SignatureCore vp prims.core)).Domain)
    (s : MULog vp prims × MsgCache prims n) :
    (simulateQ (implL optRand n pks) (instImpl g t)).run s =
      simulateQ (portAns g) ((implLP optRand n pks t).run s) := by
  rcases t with k | q | im
  · simp only [implLP, instImpl, simulateQ_spec_query]
    simp only [implL]
    erw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run, QueryImpl.liftTarget_apply_run]
    simp only [QueryImpl.ofLift_apply, simulateQ_map]
    show _ = _ <$> simulateQ (portAns g) (liftM ((MUOSpecP prims n).query (.inl k)))
    rw [simulateQ_spec_query]
    rfl
  · simp [implLP, instImpl, portAns]
  · simp only [instImpl, simulateQ_spec_query]
    show (implL optRand n pks (.inr im)).run s = _
    show (sigL optRand n pks im).run s.2 >>= _ =
      simulateQ (portAns g) ((sigLP optRand n pks im).run s.2 >>= _)
    rw [simulateQ_bind, portAns_sigLP]
    simp

/-- **Fusion.** Answering the port of the open `n`-user ITSR port program by `g` gives
`itsrOpenMU n` at the forger program with its port answered by `g`. -/
theorem itsrOpenMUP_fusion (n : ℕ) (pkSeedDist : ProbComp prims.PkSeed) (g : CF St Blk)
    (mainP : MUPortProg vp prims) :
    simulateQ (portAns g) (itsrOpenMUP optRand n pkSeedDist mainP) =
      itsrOpenMU n (⟨fun pks => simulateQ (instImpl g) (mainP pks)⟩ :
        MUForger vp prims optRand pkSeedDist n) := by
  unfold itsrOpenMUP itsrOpenMU
  simp only [simulateQ_bind, simulateQ_pure, portAns_liftM, portAns_keysLP]
  refine bind_congr fun seeds => bind_congr fun pks => ?_
  congr 1
  exact (Ideal.simulateQ_run_simulateQ_eq_of_step (instImpl g) _ _ (portAns g)
    (fun t s => implLP_step optRand g n pks t s) _ ([], ∅)).symm

end Open

/-! ## The typed port forger of a byte-level `n`-user port forger -/

section Typed

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [Inhabited prims.Y]

variable (codec : CoreWireCodec vp.params prims.core)

/-- Port variant of `Coded.signingImpl` for `n` users. -/
def signPMU : QueryImpl (MUFSpecP (List Byte))
    (OracleComp (MUFSpecP (GeneralScheme.SignatureCore vp prims.core)))
  | .inl n => (liftM ((MUFSpecP (GeneralScheme.SignatureCore vp prims.core)).query (.inl n)) :
      OracleComp (MUFSpecP (GeneralScheme.SignatureCore vp prims.core)) _)
  | .inr (.inl q) =>
      (liftM ((MUFSpecP (GeneralScheme.SignatureCore vp prims.core)).query (.inr (.inl q))) :
        OracleComp (MUFSpecP (GeneralScheme.SignatureCore vp prims.core)) _)
  | .inr (.inr im) => Option.map (encodeSignature vp codec) <$>
      (liftM ((MUFSpecP (GeneralScheme.SignatureCore vp prims.core)).query (.inr (.inr im))) :
        OracleComp (MUFSpecP (GeneralScheme.SignatureCore vp prims.core))
          (Option (GeneralScheme.SignatureCore vp prims.core)))

/-- Port variant of `Coded.readForgery` for `n` users. -/
def readPMU (out : (ℕ × List Byte) × Option (List Byte)) :
    (ℕ × List Byte) × Option (GeneralScheme.SignatureCore vp prims.core) :=
  (out.1, match out.2 with
    | none => none
    | some b => (decodeSignature vp codec b).toOption)

/-- **The typed `n`-user port forger built from a byte-level one.** -/
def typedPMU (mb : List (List Byte) →
      OracleComp (MUFSpecP (List Byte)) ((ℕ × List Byte) × Option (List Byte))) :
    MUPortProg vp prims :=
  fun pks => readPMU codec <$> simulateQ (signPMU codec) (mb (pks.map (encodePublicKey codec)))

variable (optRand : PublicKeyCore prims.core → ProbComp prims.Y)
  (pkSeedDist : ProbComp prims.PkSeed)

theorem readPMU_eq (n : ℕ) (out : (ℕ × List Byte) × Option (List Byte)) :
    readPMU (vp := vp) codec out =
      Coded.readForgery ((bytesView vp prims codec optRand pkSeedDist).mu n) none out := by
  obtain ⟨im, _ | b⟩ := out
  · rfl
  · show (im, (decodeSignature vp codec b).toOption) =
      (im, (((decodeSignature vp codec b).toOption).map some).getD none)
    cases (decodeSignature vp codec b).toOption <;> rfl

/-- **Answering the port of `typedPMU codec mb` by `g`** gives the typed `n`-user forger built
from the byte forger with its port answered by `g`. -/
theorem typedPMU_inst (n : ℕ) (g : CF St Blk)
    (mb : List (List Byte) →
      OracleComp (MUFSpecP (List Byte)) ((ℕ × List Byte) × Option (List Byte)))
    (pks : List (PublicKeyCore prims.core)) :
    simulateQ (instImpl g) (typedPMU codec mb pks) =
      (bytesToTypedMU (n := n) (codec := codec) (optRand := optRand) (pkSeedDist := pkSeedDist)
        ⟨fun pkb => simulateQ (instImpl g) (mb pkb)⟩).main pks := by
  have hc : ∀ {α : Type} (X : OracleComp (MUFSpecP (List Byte)) α),
      simulateQ (instImpl g) (simulateQ (signPMU codec) X) =
        simulateQ (Coded.signingImpl ((bytesView vp prims codec optRand pkSeedDist).mu n))
          (simulateQ (instImpl g) X) := by
    intro α X
    refine simulateQ_comm_of_step _ _ _ _ (fun t => ?_) X
    rcases t with k | q | im
    · simp [signPMU, instImpl, Coded.signingImpl]
    · simp [signPMU, instImpl]
    · simp [signPMU, instImpl, Coded.signingImpl, bytesView, Coded.View.mu]
  show simulateQ (instImpl g) (readPMU codec <$> simulateQ (signPMU codec)
      (mb (pks.map (encodePublicKey codec)))) =
    Coded.readForgery ((bytesView vp prims codec optRand pkSeedDist).mu n) none <$>
      simulateQ (Coded.signingImpl ((bytesView vp prims codec optRand pkSeedDist).mu n))
        (simulateQ (instImpl g) (mb (pks.map (encodePublicKey codec))))
  rw [simulateQ_map, hc]
  exact congrArg (· <$> _) (funext (readPMU_eq codec optRand pkSeedDist n))

/-- Each step of `signPMU` issues exactly the query it translates. -/
theorem typedPMU_bound (pb : (MUFSpecP (List Byte)).Domain → Bool)
    (pt : (MUFSpecP (GeneralScheme.SignatureCore vp prims.core)).Domain → Bool)
    (hpq : ∀ (k : ℕ) (q : St × Blk) (im : ℕ × List Byte),
      pt (.inl k) = pb (.inl k) ∧ pt (.inr (.inl q)) = pb (.inr (.inl q)) ∧
        pt (.inr (.inr im)) = pb (.inr (.inr im)))
    (mb : List (List Byte) →
      OracleComp (MUFSpecP (List Byte)) ((ℕ × List Byte) × Option (List Byte)))
    (pks : List (PublicKeyCore prims.core)) (c : ℕ)
    (h : IsQueryBoundP (mb (pks.map (encodePublicKey codec))) (fun i => pb i = true) c) :
    IsQueryBoundP (typedPMU codec mb pks) (fun i => pt i = true) c := by
  unfold typedPMU
  rw [isQueryBoundP_map_iff]
  refine IsQueryBoundP.simulateQ_of_step h (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with k | q | im
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
    · show IsQueryBoundP (_ <$> _) _ _
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  · rcases t with k | q | im
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' =>
        absurd (((hpq k default (0, [])).1).symm.trans h') ht
    · exact (isQueryBoundP_query_iff _ _ _).2 fun h' =>
        absurd (((hpq 0 q (0, [])).2.1).symm.trans h') ht
    · show IsQueryBoundP (_ <$> _) _ _
      rw [isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ _).2 fun h' =>
        absurd (((hpq 0 default im).2.2).symm.trans h') ht

theorem typedPMU_out
    (mb : List (List Byte) →
      OracleComp (MUFSpecP (List Byte)) ((ℕ × List Byte) × Option (List Byte)))
    (pks : List (PublicKeyCore prims.core))
    (z : (ℕ × List Byte) × Option (GeneralScheme.SignatureCore vp prims.core))
    (hz : z ∈ support (typedPMU codec mb pks)) :
    ∃ out ∈ support (mb (pks.map (encodePublicKey codec))), z.1 = out.1 := by
  unfold typedPMU at hz
  rw [support_map] at hz
  obtain ⟨out, hout, rfl⟩ := hz
  exact ⟨out, support_simulateQ_subset _ _ hout, rfl⟩

end Typed

end Ideal.Realize.ItsrMU
