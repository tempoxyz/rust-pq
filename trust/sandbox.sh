#!/usr/bin/env bash
# Run a build or check command in bubblewrap: whole filesystem read-only, only the given
# directories writable, private /tmp, no network, no other namespaces shared, dies with parent.
# No user namespaces can be made inside (--disable-userns).
#
#   trust/sandbox.sh --rw DIR [--rw DIR ...] -- COMMAND ...
#
# Fails closed: if bubblewrap is missing or cannot create the namespaces, the command does not
# run and the exit status is 125. TRUST_SANDBOX=off runs without bubblewrap and prints a warning
# that the receipt records (receipt.py reads TRUST_SANDBOX).
#
# Second tier: inside bubblewrap the command runs under trust/confine.py (Landlock write and TCP
# ruleset, seccomp filter), which does not depend on bubblewrap's mounts and also fails closed
# (exit 125). TRUST_SECCOMP=off switches it off and taints the receipt.
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
PY="$(command -v python3 || true)"
[ -n "$PY" ] || { echo "sandbox: python3 not found for the second tier; refusing to run" >&2; exit 125; }
CONF=()
RW=()
while [ $# -gt 0 ]; do
  case "$1" in
    --rw) RW+=(--bind "$2" "$2"); CONF+=(--rw "$2"); shift 2 ;;
    --) shift; break ;;
    *) echo "sandbox: unknown option $1" >&2; exit 2 ;;
  esac
done
[ $# -gt 0 ] || { echo "sandbox: no command" >&2; exit 2; }
if [ "${TRUST_SANDBOX:-on}" = off ]; then
  echo "sandbox: WARNING running without bubblewrap (TRUST_SANDBOX=off)" >&2
  exec "$PY" "$HERE/confine.py" ${CONF[@]+"${CONF[@]}"} -- "$@"
fi
BWRAP="$(command -v bwrap || true)"
[ -n "$BWRAP" ] || { echo "sandbox: bubblewrap not found; refusing to run unsandboxed" >&2; exit 125; }
"$BWRAP" --unshare-all --die-with-parent --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp true \
  || { echo "sandbox: bubblewrap cannot create namespaces; refusing to run" >&2; exit 125; }
exec "$BWRAP" --unshare-all --unshare-user --disable-userns --die-with-parent --new-session \
  --ro-bind / / --dev /dev --proc /proc --tmpfs /tmp --tmpfs /run \
  "${RW[@]}" --chdir "$PWD" -- "$PY" "$HERE/confine.py" ${CONF[@]+"${CONF[@]}"} -- "$@"
