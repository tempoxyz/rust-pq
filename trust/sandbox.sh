#!/usr/bin/env bash
# Run a build or check command in bubblewrap: whole filesystem read-only, only the given
# directories writable, private /tmp, no network, no other namespaces shared, dies with parent.
#
#   trust/sandbox.sh --rw DIR [--rw DIR ...] -- COMMAND ...
#
# Fails closed: if bubblewrap is missing or cannot create the namespaces, the command does not
# run and the exit status is 125. TRUST_SANDBOX=off runs unsandboxed and prints a warning that
# the receipt records (receipt.py reads TRUST_SANDBOX).
set -euo pipefail
RW=()
while [ $# -gt 0 ]; do
  case "$1" in
    --rw) RW+=(--bind "$2" "$2"); shift 2 ;;
    --) shift; break ;;
    *) echo "sandbox: unknown option $1" >&2; exit 2 ;;
  esac
done
[ $# -gt 0 ] || { echo "sandbox: no command" >&2; exit 2; }
if [ "${TRUST_SANDBOX:-on}" = off ]; then
  echo "sandbox: WARNING running unsandboxed (TRUST_SANDBOX=off)" >&2
  exec "$@"
fi
BWRAP="$(command -v bwrap || true)"
[ -n "$BWRAP" ] || { echo "sandbox: bubblewrap not found; refusing to run unsandboxed" >&2; exit 125; }
"$BWRAP" --unshare-all --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp true \
  || { echo "sandbox: bubblewrap cannot create namespaces; refusing to run" >&2; exit 125; }
exec "$BWRAP" --unshare-all --die-with-parent --new-session \
  --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run \
  "${RW[@]}" --chdir "$PWD" -- "$@"
