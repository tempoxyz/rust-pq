#!/usr/bin/env python3
"""Remove orphaned .olean build outputs whose source .lean file no longer exists.

Used before security-hw/scripts/check.sh so a restored Lake cache from an older
commit does not leave behind stale .olean files for deleted or renamed modules.
"""
import json
import os
import re
import sys


def load_libs(lakefile_path: str, base: str):
    libs, cur = [], None
    with open(lakefile_path, encoding="utf-8") as f:
        for raw in f:
            line = raw.strip()
            if line.startswith("[["):
                cur = {} if line == "[[lean_lib]]" else None
                if cur is not None:
                    libs.append(cur)
                continue
            m = re.match(r"(\w+)\s*=\s*(.*)$", line)
            if cur is not None and m:
                cur[m.group(1)] = json.loads(m.group(2))
    return [
        (os.path.normpath(os.path.join(base, lib.get("srcDir", "."))), lib.get("roots", [lib["name"]]))
        for lib in libs
    ]


def main() -> int:
    if len(sys.argv) != 2:
        print("usage: prune-stale-oleans.py <workspace-dir>", file=sys.stderr)
        return 2
    base = os.path.abspath(sys.argv[1])
    build_dir = os.path.join(base, ".lake", "build", "lib", "lean")
    if not os.path.isdir(build_dir):
        return 0

    entries = load_libs(os.path.join(base, "lakefile.toml"), base)
    removed = 0
    for root, _, files in os.walk(build_dir):
        for fn in files:
            if not fn.endswith(".olean"):
                continue
            full = os.path.join(root, fn)
            rel_no_ext = os.path.relpath(full, build_dir)[:-6]
            mod = rel_no_ext.replace(os.sep, ".")
            src_rel = rel_no_ext + ".lean"
            has_src = any(
                (mod == r or mod.startswith(r + "."))
                and os.path.isfile(os.path.join(src, src_rel))
                for src, roots in entries
                for r in roots
            )
            if not has_src:
                stem = full[:-6]
                for ext in (".olean", ".olean.server", ".olean.private", ".ilean", ".trace", ".hash"):
                    p = stem + ext
                    if os.path.exists(p):
                        os.remove(p)
                removed += 1
    print(f"pruned {removed} orphaned module(s) from {sys.argv[1]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
