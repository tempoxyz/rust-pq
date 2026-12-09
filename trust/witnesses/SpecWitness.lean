/-
Satisfiability witnesses for the hypotheses of the headline theorems (scripts/lean-headline-theorems.txt).

For each theorem T with hypotheses, Witness.T proves that the hypotheses can hold together: its
statement is the existential closure of T's binders up to its last hypothesis, with the hypotheses
conjoined (trust/Trust/SatGoal.lean). speclock rebuilds that goal from T's kernel statement and has
the kernel check Witness.T against it, so a witness only counts while it still matches T.
-/
import SpecWitness.Lib
import SpecWitness.Sets
import SpecWitness.Singles
import SpecWitness.Totality
