#!/bin/sh
# Re-extract the adapter from its production crate, then verify the trait methods
# against each feature build of the core. `--extract` only writes the translation.
# The adapter is extracted with `hazmat`, a superset of the default build: it adds the
# KAT entry points (`Core::sign_internal`, `Core::verify_internal`, `slh_*_internal`).
set -eu
cd "$(dirname "$0")/.."
root=$PWD
export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
(cd compat && "$root/.tools/aeneas/charon/bin/charon" cargo --preset=aeneas \
  --dest-file "$scratch/facade.llbc" --opaque 'slhdsa::params' \
  --start-from '{impl crate::params::DerAlgorithm for _}' \
  --start-from '{impl crate::params::Core for _}' \
  --start-from '{impl signature::Signer for crate::signing_key::SigningKey}::try_sign' \
  --start-from '{impl signature::Verifier for crate::verifying_key::VerifyingKey}::verify' \
  --start-from 'crate::signing_key::SigningKey::try_sign_with_context' \
  --start-from 'crate::verifying_key::VerifyingKey::try_verify_with_context' \
  --start-from 'crate::signing_key::SigningKey::new' \
  --start-from '{impl signature::RandomizedSigner for crate::signing_key::SigningKey}::try_sign_with_rng' \
  --start-from '{impl core::convert::TryFrom for crate::signature_encoding::Signature}::try_from' \
  --start-from '{impl core::convert::TryFrom for crate::verifying_key::VerifyingKey}::try_from' \
  --start-from '{impl core::convert::TryFrom for crate::signing_key::SigningKey}::try_from' \
  -- --locked --features hazmat)
"$root/.tools/aeneas/bin/aeneas" -backend lean -abort-on-error -no-progress-bar \
  -dest "$scratch" -split-files "$scratch/facade.llbc"
for f in Types Funs; do
  awk -v p="'$root/rust/" '{
    while ((i = index($0, p)) > 0)
      $0 = substr($0, 1, i - 1) "\047../rust/" substr($0, i + length(p))
    print
  }' "$scratch/$f.lean" > "$scratch/$f.norm.lean"
  mv "$scratch/$f.norm.lean" "$scratch/$f.lean"
  case "${1:-}" in
    --regenerate|--extract) cp "$scratch/$f.lean" "lean/Facade/$f.lean" ;;
    "") cmp "$scratch/$f.lean" "lean/Facade/$f.lean" ;;
    *) echo "usage: $0 [--regenerate | --extract]" >&2; exit 2 ;;
  esac
done
[ "${1:-}" != --extract ] || exit 0
for project in lean lean-hw; do
  (cd "$project" && lake build Facade)
  for file in Multipart MultipartApi Sign Verify Keygen Randomized Parse Der; do
    (cd "$project" && lake env lean "Facade/$file.lean") > "$scratch/axioms"
    case "$file" in
      Multipart) expected=1 ;;
      MultipartApi) expected=3 ;;
      Sign|Verify) expected=25 ;;
      Keygen|Randomized|Parse|Der) expected=12 ;;
    esac
    printed=$(grep -c '^#print axioms ' "$project/Facade/$file.lean")
    checked=$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$scratch/axioms" || true)
    [ "$printed" -eq "$expected" ] && [ "$checked" -eq "$expected" ] || {
      cat "$scratch/axioms" >&2
      exit 1
    }
  done
done
