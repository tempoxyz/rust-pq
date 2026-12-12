#!/usr/bin/env bash
# Regenerate the sliced sail-arm model and its Lean translation.
#   SAIL_ARM: sail-arm checkout (commit 329d5009fe33afcf6fa2cda0e52c1c1ed3d8a1d8), default ~/work/sail-arm
#   needs: Sail e9e7eb3180b84176272905fc5afa00f7efdd901d on PATH or in opam switch "sail"
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
SAIL_ARM=$(cd "${SAIL_ARM:-$HOME/work/sail-arm}" && pwd)
S=$SAIL_ARM/arm-v9.4-a/src
if ! command -v sail >/dev/null; then
  eval "$(opam env --switch=sail)"
fi
if [[ ${1:-} == verify ]]; then
  # No writes to the committed model, even if the translation fails.
  src=$here
  here=$(mktemp -d)
  trap 'rm -rf "$here"' EXIT
  cp -R "$src/sail" "$here/"
  cp "$src/bridge/lean-toolchain" "$here/"
  ln -s "$src/deps" "$here/deps"
fi
cd "$here"
mkdir -p gen
python3 sail/filter_decode.py "$S/instrs64.sail" gen/instrs64_bridge.sail sail/keep_decode.txt
python3 sail/make_cuts.py "$S"/*.sail sail/cuts.txt gen/cuts.sail
SRCS=("$S"/{prelude,decode_start,builtins,v8_base,stubs,interrupts,interface,devices,impdefs,mem,sysregs_autogen,sysregs,reset}.sail
      gen/instrs64_bridge.sail "$S"/{decode_end,fetch,map_clauses,event_clauses}.sail sail/bridge.sail)
# 1. slice to everything bridge_step depends on (after the splices)
L=$(sail --dir)/lib
roots=$(python3 sail/overload_roots.py "$L"/{vector,vector_dec,arith,flow,option}.sail "$S/prelude.sail")
printf ':slice_roots bridge_step %s\n:slice\n:ast gen/sliced.sail\n:quit\n' "$roots" > gen/slice.isail
sail --splice gen/cuts.sail --splice sail/flat_translate.sail --is gen/slice.isail "${SRCS[@]}" > gen/slice.log 2>&1 || { tail -c 3000 gen/slice.log; exit 1; }
python3 sail/strip_core.py gen/sliced.sail gen/sliced_nc.sail
python3 sail/fnsizes.py gen/sliced_nc.sail 0 | sed -n '1p'
if [ "${1:-}" = slice ]; then exit 0; fi
# 2. Lean translation (flags follow sail-arm's "make lean", minus -lean-noncomputable)
rm -rf gen/lean; mkdir -p gen/lean
sail -lean --lean-force-output --lean-output-dir gen/lean -o Armv9Bridge -undefined_gen -memo_z3 --lean-single-file --lean-lib-path "../../../deps/lean-sail" \
  --lean-line-width 200 --lean-import-file sail/BridgeExtras.lean \
  gen/sliced_nc.sail > gen/lean.log 2>&1 || { tail -c 3000 gen/lean.log; exit 1; }
(cd gen/lean/Armv9Bridge && lake update >/dev/null 2>&1)
if [[ ${1:-} == verify ]]; then
  python3 -I -B sail/compare_model.py "$src/gen" "$here/gen" "$SAIL_ARM" "$L"
else
  echo generated
fi
