# gen: proof generators

`permute` proofs are generated, so a recompile that moves registers or stack slots costs a rerun,
not a rewrite. The generated Lean is checked like any other proof; the scripts are not trusted.

```sh
uv run --with unicorn --with capstone --with pyelftools python gen/discover.py \
  bin/slhdsa-harness.elf shake2567permute > gen/permute.json
python3 gen/permute_lean.py gen/permute.json bin/slhdsa-harness.elf Harness/Permute
```

- `discover.py` emulates the function (Unicorn) on random lanes and records, at every loop-header
  visit, where each lane is held and how it is rotated. It keeps only locations that hold for all
  24 rounds, checked against a Python FIPS 202 reference (`keccak.py`). It also classifies every
  stack slot (lane, saved register, state pointer, untouched) using sentinel values, and reads
  which slots and registers each region of the code touches.
- `permute_lean.py` emits `Code`, `Round`, `Loop`, `Prologue`, `Epilogue` and `Proof` from those
  facts. It asserts the shape it supports (a register counter, every callee-saved register spilled,
  no SIMD) and fails otherwise.
