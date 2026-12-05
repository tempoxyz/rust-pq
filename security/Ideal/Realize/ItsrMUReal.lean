import Ideal.Realize.ItsrMUOpen
import Ideal.Realize.ItsrBound

/-!
# The multi-user ITSR realiser: the program and its correctness at a table

* `MUForgerI`: ONE ideal-model forger against `n` users of byte-level SLH-DSA-SHA2-128s
  (public keys as bytes, signing queries `(j, M) ↦ Option (signature bytes)`, compression
  queries); `S.inst optRand pkSeedDist n g` answers its compression queries with `g`, and
  `S.typed optRand pkSeedDist n g = bytesToTypedMU (S.inst …)` is the typed `n`-user forger the
  multi-user reduction runs;
* **`itsrMUA S oR d n`**: the realising program (one program for all tables): the open
  `n`-user ITSR port program of the typed port forger, secrets drawn lazily, interpreted in the
  fine ITSR game by `Itsr.outerImpl` (port queries become raw compression queries, hash
  queries chain queries);
* `itsrMUA_main_eq`: at every table `g`, the lazy multi-user ITSR adversary built over
  `R₀ (thG g) (hmG g)` from the forger is `instItsrF (itsrMUA S oR d n) g` (equality of `main`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security KeyedHash

namespace Ideal

/-- A dummy `PK.seed` over a compression function, for the dummy ITSR candidate of the
multi-user adversaries. -/
instance instInhabitedPkSeedC (c : CompressFn) : Inhabited (primsG c).PkSeed :=
  ⟨Vector.replicate 16 0⟩

end Ideal

namespace Ideal.Realize.ItsrMU

open Reduction Reduction.Lazy Reduction.MultiUser Ideal.Realize Ideal.Realize.Itsr Ideal.Itsr

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- The dummy `PK.seed` over the reference core (the same as `instInhabitedPkSeedC`). -/
instance (priority := high) instInhabitedPkSeed₀ : Inhabited core₀.PkSeed :=
  ⟨Vector.replicate 16 0⟩

/-! ## Ideal-model forgers against `n` users -/

/-- An ideal-model forger against `n` users of byte-level SLH-DSA-SHA2-128s: given the `n`
public keys as bytes, an oracle program with uniform sampling, **compression-function queries**
and a signing oracle (`(j, M)` to `Option` signature bytes), returning a user and message and a
signature. -/
structure MUForgerI where
  main : List (List Byte) →
    OracleComp (MUFSpecP (List Byte)) ((ℕ × List Byte) × Option (List Byte))

section Forger

variable (S : MUForgerI)
  (optRand : ∀ g : CF St Blk, PublicKeyCore (primsG (liftC g)).core → ProbComp (primsG (liftC g)).Y)
  (pkSeedDist : ProbComp (Bytes 16)) (n : ℕ)

/-- The byte-level `n`-user strong forger at the table `g`. -/
def MUForgerI.inst (g : CF St Blk) :
    BytesMUForger Link.vp (primsG (liftC g)) (codecG g) (optRand g) pkSeedDist n where
  main pks := simulateQ (instImpl g) (S.main pks)

/-- The typed `n`-user forger the multi-user reduction builds from the forger at the table `g`. -/
noncomputable def MUForgerI.typed (g : CF St Blk) :
    MUForger Link.vp (primsG (liftC g)) (optRand g) pkSeedDist n :=
  bytesToTypedMU (S.inst optRand pkSeedDist n g)

end Forger

/-! ## The program -/

/-- **The realising program**: the open `n`-user ITSR program of the forger's typed port
program, secrets drawn lazily, interpreted by `outerImpl`. -/
noncomputable def itsrMUA (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16))
    (d : ProbComp (Bytes 16)) (n : ℕ) : OracleComp ASpec (Bytes 16 × X128) :=
  simulateQ outerImpl
    (lazyRes (itsrOpenMUP (prims := P₀) (oR₀ oR) n d (typedPMU codec₀ S.main)))

/-- The open port program does not depend on `Thash`, `H_msg` (definitional, checked by the
kernel). -/
theorem itsrOpenMUP_TH (T : Bytes 16 → Bytes 22 → List (Bytes 16) → Bytes 16)
    (H : Bytes 16 → Bytes 16 → Bytes 16 → List Byte → Bytes 30) (S : MUForgerI)
    (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16)) (n : ℕ) :
    itsrOpenMUP (prims := R₀ T H) (oR₀ oR) n d (typedPMU codec₀ S.main) =
      itsrOpenMUP (prims := P₀) (oR₀ oR) n d (typedPMU codec₀ S.main) := by
  krfl

/-- **Correctness at a table**, for any `Thash`, `H_msg` that the chains compute at `g`: the lazy
`n`-user ITSR adversary over `R₀ T H` built from the forger with its compression queries
answered by `g` is the realising program instantiated at `g`. -/
theorem itsrMUA_main_eq_gen (g : CF St Blk) (T : Bytes 16 → Bytes 22 → List (Bytes 16) → Bytes 16)
    (H : Bytes 16 → Bytes 16 → Bytes 16 → List Byte → Bytes 30)
    (hH : ∀ h, simulateQ (instImplF IV128 g) (hashCh h) =
      pure (f := OracleComp (unifSpec + ITSRTargetSpec X128 (Bytes 16)))
        (α := (publicHashSpec core₀).Range h) (implTH T H h))
    (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16))
    (n : ℕ) :
    (bItsrMUL n (bytesToTypedMU (prims := R₀ T H) (codec := codec₀) (optRand := oR₀ oR)
      (pkSeedDist := d) ⟨fun pks => simulateQ (instImpl g) (S.main pks)⟩)).main =
      simulateQ (instImplF IV128 g) (itsrMUA S oR d n) := by
  have hB : bytesToTypedMU (prims := R₀ T H) (codec := codec₀) (optRand := oR₀ oR)
      (pkSeedDist := d) (n := n) ⟨fun pks => simulateQ (instImpl g) (S.main pks)⟩ =
      (⟨fun pks => simulateQ (instImpl g) (typedPMU (prims := R₀ T H) codec₀ S.main pks)⟩ :
        MUForger Link.vp (R₀ T H) (oR₀ oR) d n) := by
    have e : (bytesToTypedMU (prims := R₀ T H) (codec := codec₀) (optRand := oR₀ oR)
        (pkSeedDist := d) (n := n) ⟨fun pks => simulateQ (instImpl g) (S.main pks)⟩).main =
        fun pks => simulateQ (instImpl g) (typedPMU (prims := R₀ T H) codec₀ S.main pks) :=
      funext fun pks => (typedPMU_inst (prims := R₀ T H) codec₀ (oR₀ oR) d n g S.main pks).symm
    rw [← e]
  show lazyRun (PublicHash.impl (R₀ T H)) (itsrOpenMU n _) = _
  rw [hB]
  have hf := itsrOpenMUP_fusion (prims := R₀ T H) (oR₀ oR) n d g (typedPMU codec₀ S.main)
  refine (congrArg (lazyRun (PublicHash.impl (R₀ T H))) hf.symm).trans ?_
  rw [lazyRun, lazyRes_portAns, impl_R₀]
  refine (simulateQ_comm_of_step (interp (implTH T H)) (portAns g) (instImplF IV128 g) outerImpl
    (outer_step g (implTH T H) hH) _).trans ?_
  unfold itsrMUA
  rw [itsrOpenMUP_TH T H S oR d n]
  krfl

/-- The `n`-user forger at the table `g` over `R₀ (thG g) (hmG g)`. -/
noncomputable abbrev forgerMU (S : MUForgerI) (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16))
    (d : ProbComp (Bytes 16)) (n : ℕ) (g : CF St Blk) :
    MUForger Link.vp (R₀ (thG g) (hmG g)) (oR₀ oR) d n :=
  bytesToTypedMU (prims := R₀ (thG g) (hmG g)) (codec := codec₀) (optRand := oR₀ oR)
    (pkSeedDist := d) ⟨fun pks => simulateQ (instImpl g) (S.main pks)⟩

theorem itsrMUA_main_eq (g : CF St Blk) (S : MUForgerI)
    (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) (d : ProbComp (Bytes 16)) (n : ℕ) :
    (bItsrMUL n (forgerMU S oR d n g)).main = simulateQ (instImplF IV128 g) (itsrMUA S oR d n) :=
  itsrMUA_main_eq_gen g (thG g) (hmG g) (hashCh_inst g) S oR d n

end Ideal.Realize.ItsrMU
