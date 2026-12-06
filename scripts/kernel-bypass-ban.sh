#!/usr/bin/env bash
# Fail on any construct that lets a declaration into the environment without the kernel checking
# it, or that trusts compiled code in a proof: skipKernelTC, addDeclWithoutChecking / addDeclCore,
# ofReduceBool / ofReduceNat, implemented_by, extern, unsafe. Comments are stripped first.
# usage: scripts/kernel-bypass-ban.sh <dir-or-file>...
set -euo pipefail
bad=$(find "$@" -name '*.lean' -not -path '*/.lake/*' -print0 | sort -z | xargs -0 perl -0ne '
  s{/-.*?-/}{ my $c = $&; $c =~ s/[^\n]//g; $c }gse; s/--[^\n]*//g;
  my $n = 0;
  for (split /\n/, $_, -1) {
    $n++;
    print "$ARGV:$n: $_\n" if /skipKernelTC|addDeclWithoutChecking|addDeclCore|ofReduceBool|ofReduceNat|implemented_by|\@\[\s*extern|\bunsafe\b/;
  }')
if [ -n "$bad" ]; then
  echo "FAIL: kernel bypass or trusted-compiler escape:"
  echo "$bad"
  exit 1
fi
echo "kernel-bypass ban: $(find "$@" -name '*.lean' -not -path '*/.lake/*' | wc -l | tr -d ' ') files clean"
