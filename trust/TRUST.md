# trust/: checking the Lean results of lean/ and lean-hw/

The scripts here re-check the Lean results of `lean/` and `lean-hw/` from their build
output, so a reader can rely on them without re-reading every proof. The tooling is the same, file
for file, as `trust/` in tempoxyz/minirust-lean; its `trust/TRUST.md` has the full
description of each check, the trusted base, and a comparison with other tools.

```
PROJECT=lean    REPO=$PWD/../lean    ./ci.sh            # lean/: preflight, sandboxed build, speclock, replay, receipt
PROJECT=lean-hw REPO=$PWD/../lean-hw WITNESS_TARGET=SpecWitnessHw ./ci.sh
python3 mutations/semantic.py OUT.json                # statement-weakening cases for lean/
MUT_PROJECT=lean-hw python3 mutations/semantic.py OUT.json
```

Lean comes from `../lean/lean-toolchain` (v4.36.0); `bwrap` must be installed and the kernel must
offer Landlock: every step that elaborates or reads build output refuses to run without either.

## What a passing run says

1. **Preflight.** Every module reached from the configured roots was scanned before elaboration and
   uses none of the banned constructs (`sorry`, `native_decide`, `bv_decide`, custom axioms,
   `implemented_by`/`extern`, elaboration-time code, local syntax and elaborators), except reviewed
   exceptions pinned to each file's SHA-256 (`config/review_exceptions.py` writes them, with a reason each).
2. **Sandboxed build.** The project and the satisfiability witnesses were built inside bubblewrap
   (no network, no new user namespaces, writes only under `.lake`), and inside that under a
   second, independent tier (`confine.py`): Landlock limits writes to the build tree and denies TCP,
   and a seccomp filter refuses namespace, mount, tracing, BPF and kernel-keyring calls and
   non-Unix sockets. Either tier missing stops the step (exit 125). Spec extraction and kernel replay
   run under the same two tiers.
3. **Spec-surface lock (speclock).** For every root theorem, the kernel term of its statement, the
   transitive meaning closure of the statement (every definition, inductive, instance and library
   declaration it depends on) and, separately, its proof closure hash to what the reviewed golden file
   (`golden/<project>.json`) records. A difference is reported as drift naming the theorem and the
   declaration that changed it; a proof-only change is a note.
   - Roots: every theorem of `scripts/lean-headline-theorems.txt` for the project, plus every
     theorem of a claim module (a module that declares a headline theorem, `root_modules`) that no
     other declaration uses, so a theorem added next to the headline ones cannot stay outside the
     lock. Structure field projections and the `mvcgen_spec` copies `@[spec]` makes are skipped.
   - Axioms: each root depends on at most `propext`, `Classical.choice`, `Quot.sound`; the
     hw-constructive theorems on at most `propext`, `Quot.sound` (`axiom_bounds`).
4. **Satisfiability witnesses.** Every root with hypotheses has a theorem `Witness.<root>` that
   the kernel accepts as the existential closure of the root's hypotheses (`witnesses/`), so no
   root holds only because its hypotheses contradict each other. The lean-hw theorems about the
   hardware paths assume a value of `Arm.haveSha2` or `Arm.haveSha512`, opaque flags no theorem can
   fix; their witnesses show the hypotheses hold for some value of the flag
   (`speclock_goal% T over% Arm.haveSha2`), accepted only for constants the config lists as
   `opaque_premises` and only after speclock checks each is opaque.
5. **Kernel replay.** The roots and their whole dependency closure were exported from the `.olean`
   files and re-checked by six kernels (Lean's C++ checker, in two modes, nanoda, con-leche,
   con-ron, lean4lean), each sandboxed; none rejected, and the export holds no axiom besides the
   three above.
6. **Theorem shape.** Every root is classified by `Trust/Shape.lean`: a theorem either states its
   result for every input, or takes as a hypothesis that the run it is about returned (`= .ok _`,
   `∃ v, … = some v` and the other forms in `success_patterns`). Such a conditional root fails the
   run unless `shape_allow` lists it with a reason and the theorems that remove the condition
   (`discharged_by`); speclock checks each named theorem exists and is itself unconditional, the
   golden records its statement hash (dropping or restating one is drift), and replay checks it with
   the roots. lean/ and lean-hw/ each have 96 conditional roots, the parameter-generic `Ct.*` trace
   lemmas; for each of the six parameter sets `witnesses/SpecWitness/Totality.lean` (written by
   `witnesses/gen_totality.py`) proves the instrumented run returns on every input with room for
   the message, so together they give the result for every such input.
7. **Receipt.** `out/receipt.json` (schema `receipt/2`) binds all of the above to the commit, the
   working-tree delta, every source hash, the golden file, the toolchain binaries and the SHA-256 of
   each step's report. Every report lists the settings that relaxed its step (a sandbox tier off,
   fewer kernels, `--accept-vacuity-debt`, a reused export, skipped tool preparation); the receipt
   collects them as `taint_reasons` and has status `verified` only when there are none, so a run
   with a relaxed step is `tainted`, never `verified`. A report that does not list its settings counts
   as relaxed. `receipt.py verify --reports DIR` re-checks the report hashes and re-derives the taint.

It does not say that the `discharged_by` theorems cover every input of the conditional root (that is a
review question, recorded in each `reason`), that the golden statements are the intended ones (that is what reviewing the golden
diff is for), that the Lean model of the Rust code is faithful, or that the translation from Rust
is correct.

## Evidence

All counts come from the JSON files in `evidence/` (rerun with the commands above).

| Check | lean/ | lean-hw/ |
| :--- | :--- | :--- |
| preflight | 198 files, 0 violations, 23 reviewed exceptions | 157 files, 0 violations, 21 reviewed exceptions |
| speclock | 367 roots (225 with hypotheses, each with a witness; 96 assume the run returned, all reviewed and discharged by 24 theorems), 4,019 meaning declarations, 0 drift | 382 roots (238 with hypotheses, each with a witness, 9 of them over `Arm.haveSha2`/`Arm.haveSha512`; 96 assume the run returned, all reviewed and discharged by 24 theorems), 4,313 meaning declarations, 0 drift |
| replay | 6/6 accept (roots and the 24 discharging theorems), export 2,962,861 lines (157 MB), axioms `Classical.choice`, `Quot.sound`, `propext` | 6/6 accept, export 4,017,121 lines (213 MB), same axioms |
| receipt | `evidence/lean.receipt.json`, `receipt.py verify` accepts | `evidence/lean-hw.receipt.json`, `receipt.py verify` accepts |

Mutation cases (each edits a copy of the tree and expects the pipeline to reject it; controls must pass):

| Case | Edit | Rejected by |
| :--- | :--- | :--- |
| R01 | `compat128.api_keygen_keyOk` loses its `public_key` conjunct | speclock: statement changed |
| R02 | `compat128.verify_internal_correct` gains a false hypothesis | build: its witness no longer typechecks |
| R03 | R02, and the witness deleted | speclock: statement changed, hypotheses without a witness |
| R04 | `Spec128.skPk` drops `n + n` bytes instead of `2 * n` | speclock: meaning closure changed, naming `Spec128.skPk` |
| R05 | a custom axiom proves a root (preflight skipped) | speclock: axiom outside the allowed set |
| R06 | a root theorem and its witness removed | speclock: root missing |
| R07 | a theorem with hypothesis `n < 0` added to a claim module | speclock: new root without a witness |
| R08 | `shape_allow` entry for `Ct.Sign.api_sign` removed | speclock: the theorem assumes success, no reviewed reason |
| R09 | `Ct.Sign.api_sign` discharged by a theorem that does not exist | speclock: `discharged_by` names a missing theorem |
| R10 | one of the six theorems discharging `Ct.Sign.api_sign` dropped from its entry | speclock: no longer discharged by a theorem the golden records |
| C01 | control: proof-only change | passes, reported as a note |
| H01 | `sha256_hw_active_eq` picks up `Classical.choice` | speclock: axiom bound |
| H02 | `opaque_premises` names a definition (`sha256.hw_active`) | speclock: not an opaque constant |
| H03 | `compress_block512_no_spec` (`Arm.haveSha512 = false`) also assumes `Arm.haveSha512 = true` | build: its witness no longer typechecks |
| H03b | H03, and the witness deleted | speclock: statement changed, hypotheses without a witness |
| H04 | a theorem with hypothesis `n < 0` added in `Slhdsa.Proofs.ChainTop` | speclock: new root without a witness |
| H05 | `Arm.haveSha2` dropped from `opaque_premises` | speclock: witnesses over it stop counting |
| C02 | control: proof-only change of `sha512_hw_active_eq` | passes, reported as a note |

Result: lean/ 11/11 (`evidence/lean.mutations-semantic.json`), lean-hw/ 7/7
(`evidence/lean-hw.mutations-semantic.json`), both run against the current speclock and theorem-shape check. The preflight, replay, receipt,
sandbox, speclock-diff and replay-verdict suites, and the guard-code mutation run (which mutates the
scripts themselves and requires those suites to notice every change), run against the shared
tooling in tempoxyz/minirust-lean (`trust/TRUST.md` there); the scripts here are byte-identical
to those (`ci.sh` aside).

## Not covered

- Of the 1,770 Lean files a build of every `lean-hw/` module and every trust-side module
  (`witnesses/SpecWitness/*` including `Totality.lean`, the speclock tool's own `Trust/*`,
  `ArmTest`, `SpecTest`) reaches, 157 are reached from the headline theorems and their
  witnesses; those are the ones preflight checks. A scan of all of them
  (`evidence/lean-hw.preflight-alltree.json`, run at d79632cf with
  `config/lean-hw.preflight-alltree.json`: the checked policy with every module as a root) reports 276 constructs in 153
  files outside that set (`run_cmd`, `partial`, `opaque`, `bv_decide`, `import Lean` in the
  speclock tool and others); none is in the checked set, and `Totality.lean` has none. Three of
  the 276 are over-matches of the `decide +native` rule on a local named `native`
  (`let native :=` / `have native :=` in `Armwide/CachedReachability.lean`,
  `Armwide/NativeWots.lean`, `Parallel/WorkerPrepared.lean`); the rule is left matching them.
- A witness shows the hypotheses can hold together, not that they are as weak as intended; a
  narrowed hypothesis shows in the golden diff and is a review question.
