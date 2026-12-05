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

## `hash::start::<N>` and inlined absorb loops

```sh
E=elf-harness/target/aarch64-unknown-none/release/slhdsa-harness
python3 gen/start_lean.py $E 24     # and 32
```

- `absorb_lean.py` fills `absorb.lean.tmpl` once per inlined `Sponge::absorb` loop: the loop's
  addresses, its three registers, the byte count and where the lanes sit (`sp + lo`, with the rate
  position at `sp + lo + 200`).
- `start_lean.py` derives `start::<24>` and `start::<32>` from the hand-written `start::<16>`
  proof. The three instances are the same 133 instructions at different addresses, apart from the
  seed length. The script regenerates each instance's `Code` and `Loops` modules, then copies
  `Start16{,Mid,Top,Ok}.lean` with every address in the function moved and the seed length set
  to N.

## `hash::thash::<N>` (N = 24, 32)

```sh
python3 gen/thash_lean.py $E 24     # and 32
```

`thash_lean.py` writes `ThashN{Code,Loops,Sq,,Ok}.lean`. The `<24>` and `<32>` instances share
one layout (a 496-byte frame: saved registers, the output buffer, the sponge copy, the sponge,
for `<24>` an 8-byte pad), so the whole proof is one template. Their differences are parameters:
the sponge offset, the buffer offset, and how the buffer is zeroed (three `xzr` word stores for
`<24>`; two `stp q0, q0` for `<32>`, which the stepper splits into 64-bit cells). The squeeze
starts at rate position 0 with N < 136, so it is unrolled: every branch is decided by the stepper.

## `hash::thash_pair::<N>`

```sh
python3 gen/thash_lean.py $E 24 pair     # and 32
python3 gen/pair16_lean.py $E
```

`thash_pair` is `thash` with a second inlined absorb. From the copy of the sponge on, it is the
same instructions at the same stack offsets, 0x6c bytes further in, apart from the register
restores. `thash_lean.py`'s `pair` mode adds the second loop, the 512-byte frame and its 64-byte
saved area (x23 too, and a pad word that is carried through unchanged). `pair16_lean.py` derives
`<16>` from the `thash::<16>` proofs: `out_raw` with the saved words where this frame keeps them,
x23 restored and one more step; `fin` relocated; the contract with both loops.
