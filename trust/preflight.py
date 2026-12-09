#!/usr/bin/env python3
"""Pre-elaboration policy check for Lean sources that are about to be built and trusted.

Runs before Lean sees a file, so nothing in the file can run code to hide from it. Starting from the
root modules in the policy, it follows every import, resolving each to its source file, and
rejects (exit 1) when any reached file:

  * names a proof-escape or trust-the-compiler construct: sorry, admit, native_decide,
    decide +native, Lean.ofReduceBool, Lean.ofReduceNat, Lean.trustCompiler, bv_decide / bv_check
    (their certificates are checked through ofReduceBool), a custom axiom;
  * attaches compiled code: @[implemented_by], @[extern], unsafe, partial (outside the reviewed
    allowlist), opaque (outside the allowlist; with implemented_by always);
  * turns off or bypasses kernel checking: set_option debug.* (debug.skipKernelTC), compiler.*,
    interpreter.*, allowUnsafeReducibility, addDeclWithoutChecking and friends;
  * extends the elaborator locally (macro, macro_rules, syntax, elab, elab_rules, notation, infix,
    prefix, postfix, declare_syntax_cat, simproc, @[term_elab]/@[command_elab]/@[tactic]/@[macro]),
    which could make a statement read differently from what it means;
  * runs code at elaboration or load time (#eval, #exit, #reduce, run_cmd, run_elab, run_meta,
    initialize, builtin_initialize);
  * imports a module outside the import allowlist.

The lexer understands nested block comments, doc comments, line comments, string, char, raw and
interpolated strings and guillemet identifiers; anything it cannot lex (an unterminated comment or
string) is a rejection, not a skip. Output is JSON: every reached file with its SHA-256, and every
violation with file, line and rule.
"""
import argparse
import hashlib
import json
import os
import re
import sys

BANNED_IDENTS = {
    "sorry": "proof escape",
    "admit": "proof escape",
    "sorryAx": "proof escape (the constant sorry elaborates to)",
    "native_decide": "trusts compiled code (Lean.ofReduceBool)",
    "ofReduceBool": "trusts compiled code",
    "ofReduceNat": "trusts compiled code",
    "trustCompiler": "trusts compiled code",
    "reduceBool": "trusts compiled code",
    "reduceNat": "trusts compiled code",
    "bv_decide": "certificate replay goes through Lean.ofReduceBool",
    "bv_check": "certificate replay goes through Lean.ofReduceBool",
    "implemented_by": "replaces a definition's compiled code",
    "extern": "replaces a definition's compiled code",
    "addDeclWithoutChecking": "adds declarations without kernel checking",
    "addDeclCore": "adds declarations below the elaborator's checks",
    "skipKernelTC": "skips kernel type checking",
    "unsafeCast": "unsafe cast",
    "unsafeBaseIO": "unsafe IO",
    "unsafeIO": "unsafe IO",
    "unsafeEIO": "unsafe IO",
    "ptrAddrUnsafe": "unsafe pointer inspection",
    "evalConst": "runs compiled code during elaboration",
    "evalDecl": "runs compiled code during elaboration",
    "compileDecl": "compiles code during elaboration",
    "enableInitializersExecution": "runs initializers",
}
BANNED_KEYWORDS = {
    "axiom": "custom axiom",
    "unsafe": "unsafe definition",
    "macro": "local syntax extension",
    "macro_rules": "local syntax extension",
    "syntax": "local syntax extension",
    "elab": "local elaborator",
    "elab_rules": "local elaborator",
    "notation": "local notation",
    "infix": "local notation",
    "infixl": "local notation",
    "infixr": "local notation",
    "prefix": "local notation",
    "postfix": "local notation",
    "declare_syntax_cat": "local syntax category",
    "simproc": "local simplification procedure",
    "dsimproc": "local simplification procedure",
    "simproc_decl": "local simplification procedure",
    "#eval": "runs code during elaboration",
    "#eval!": "runs code during elaboration",
    "#exit": "stops elaboration of the rest of the file",
    "#reduce": "reduction outside a kernel-checked declaration",
    "run_cmd": "runs code during elaboration",
    "run_elab": "runs code during elaboration",
    "run_meta": "runs code during elaboration",
    "initialize": "runs code at load time",
    "builtin_initialize": "runs code at load time",
    # commands that expand to an initialize block
    "register_simp_attr": "registers an attribute at load time",
    "register_label_attr": "registers an attribute at load time",
    "register_option": "registers an option at load time",
    "register_builtin_option": "registers an option at load time",
    "register_tactic_tag": "registers a tactic tag at load time",
    "register_error_explanation": "registers an error explanation at load time",
    "register_linter_set": "registers a linter set at load time",
    "register_parser_alias": "registers a parser alias at load time",
    "register_simp_like_tactic": "registers a tactic at load time",
    "declare_simp_like_tactic": "declares a tactic",
    "declare_config_elab": "declares an elaborator",
    "declare_aesop_rule_sets": "registers rule sets at load time",
    "initialize_simps_projections": "runs code during elaboration",
    "partial": "partial definition",
    "opaque": "opaque constant",
}
NOTATION_CMDS = {"prefix", "postfix", "infix", "infixl", "infixr", "notation"}
BANNED_ATTRS = {"term_elab", "command_elab", "tactic", "macro", "builtin_term_elab",
                "builtin_command_elab", "builtin_tactic", "builtin_macro", "export", "init",
                "builtin_init", "csimp", "implemented_by", "extern", "never_extract"}
OPTION_DENY_PREFIXES = ("debug.", "compiler.", "interpreter.", "bootstrap.")
OPTION_DENY = {"allowUnsafeReducibility", "Elab.async"}

IDENT_START = re.compile(r"[A-Za-z_\u00c0-\u024f\u0370-\u03ff\u1f00-\u1fff\u2100-\u214f]")
IDENT_REST = re.compile(r"[A-Za-z0-9_'!?\u00c0-\u024f\u0370-\u03ff\u1f00-\u1fff\u2080-\u209c\u2100-\u214f]")
DECL_START = {"def", "theorem", "lemma", "abbrev", "instance", "structure", "inductive", "class",
              "example", "opaque", "axiom", "namespace", "section", "end", "open", "variable",
              "universe", "set_option", "attribute", "mutual", "private", "protected", "noncomputable",
              "@[", "deriving", "local", "scoped", "public", "export", "omit", "include"}


class LexError(Exception):
    pass


def lex(text, base_line=1):
    """(kind, value, line) for identifiers, #-commands and symbols; comments are dropped, string
    and char literals become one 'str' token (s!/m!/f! interpolations are lexed as code)."""
    i, n, line = 0, len(text), base_line
    out = []
    while i < n:
        c = text[i]
        if c == "\n":
            line += 1
            i += 1
        elif c.isspace():
            i += 1
        elif text.startswith("/-", i):
            depth, j, start = 1, i + 2, line
            while j < n and depth:
                if text.startswith("/-", j):
                    depth += 1
                    j += 2
                elif text.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    if text[j] == "\n":
                        line += 1
                    j += 1
            if depth:
                raise LexError(f"unterminated block comment starting at line {start}")
            i = j
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
        elif c == "r" and re.match(r'r#*"', text[i:i + 64]) and not (i and IDENT_REST.match(text[i - 1])):
            m = re.match(r'r(#*)"', text[i:])
            close = '"' + m.group(1)
            j = text.find(close, i + len(m.group(0)))
            if j < 0:
                raise LexError(f"unterminated raw string at line {line}")
            line += text.count("\n", i, j)
            i = j + len(close)
            out.append(("str", "", line))
        elif c == '"':
            j, start = i + 1, line
            while True:
                if j >= n:
                    raise LexError(f"unterminated string starting at line {start}")
                if text[j] == "\\":
                    j += 2
                    continue
                if text[j] == "\n":
                    line += 1
                if text[j] == '"':
                    break
                j += 1
            if i > 0 and text[i - 1] == "!":
                body = text[i + 1:j]
                for m in re.finditer(r"\{([^{}]*)\}", body):
                    out.extend((k, v, start) for k, v, _ in lex(m.group(1), start))
            i = j + 1
            out.append(("str", "", start))
        elif c == "'" and i + 2 < n and (text[i + 2] == "'" or text[i + 1] == "\\") and not (i and IDENT_REST.match(text[i - 1])):
            j = text.find("'", i + 2)
            if j < 0 or j - i > 12:
                raise LexError(f"malformed char literal at line {line}")
            i = j + 1
            out.append(("str", "", line))
        elif c == "\u00ab":
            j = text.find("\u00bb", i)
            if j < 0:
                raise LexError(f"unterminated guillemet identifier at line {line}")
            out.append(("qident", text[i + 1:j], line))
            i = j + 1
        elif c == "#" and i + 1 < n and text[i + 1].isalpha():
            j = i + 1
            while j < n and (text[j].isalnum() or text[j] in "_!"):
                j += 1
            out.append(("kw", text[i:j], line))
            i = j
        elif IDENT_START.match(c):
            j = i + 1
            while j < n:
                if IDENT_REST.match(text[j]):
                    j += 1
                elif text[j] == "." and j + 1 < n and (IDENT_START.match(text[j + 1]) or text[j + 1] == "\u00ab"):
                    j += 1
                elif text[j] == "\u00ab":
                    k = text.find("\u00bb", j)
                    if k < 0:
                        raise LexError(f"unterminated guillemet identifier at line {line}")
                    j = k + 1
                else:
                    break
            out.append(("ident", text[i:j].replace("\u00ab", "").replace("\u00bb", ""), line))
            i = j
        elif text.startswith("@[", i):
            out.append(("sym", "@[", line))
            i += 2
        else:
            out.append(("sym", c, line))
            i += 1
    return out


def at_command_start(toks, idx):
    """True when token idx begins a command: first token, or the previous token ends a line that
    the next token starts (approximated by: previous is a modifier or the token is first on its
    line)."""
    if idx == 0:
        return True
    prev = toks[idx - 1]
    if prev[1] in ("local", "scoped", "private", "protected", "public", "noncomputable", "]", "in"):
        return True
    return prev[2] < toks[idx][2]


def scan(text, allow_partial=False, allow_opaque=False):
    """(violations, imports) for one file; violations are (line, rule, detail)."""
    v = []
    try:
        toks = lex(text)
    except LexError as e:
        return [(0, "lex", str(e))], []
    imports = []
    k = 0
    if k < len(toks) and toks[k][1] == "module":
        k += 1
    while k < len(toks):
        if toks[k][1] in ("public", "meta", "private") and k + 1 < len(toks) and toks[k + 1][1] in ("import", "meta"):
            k += 1
            continue
        if toks[k][1] == "import":
            if k + 1 < len(toks) and toks[k + 1][1] == "all":
                k += 1
            if k + 1 >= len(toks) or toks[k + 1][0] != "ident":
                v.append((toks[k][2], "import", "malformed import"))
                break
            imports.append((toks[k + 1][1], toks[k + 1][2]))
            k += 2
            continue
        break
    for idx in range(k, len(toks)):
        if toks[idx][1] == "import" and at_command_start(toks, idx):
            v.append((toks[idx][2], "import", "import after the header"))
    attr_depth, attr_open = 0, ""
    for idx, (kind, val, line) in enumerate(toks):
        prev = toks[idx - 1][1] if idx else ""
        nxt_tok = toks[idx + 1] if idx + 1 < len(toks) else ("", "", 0)
        nxt = nxt_tok[1]
        # attribute lists: @[...] and the attribute [...] command (nested brackets are arguments)
        if kind == "sym" and val == "@[":
            attr_depth, attr_open = 1, "@["
            continue
        if kind == "sym" and val == "[" and prev == "attribute" and not attr_depth:
            attr_depth, attr_open = 1, "attribute ["
            continue
        if attr_depth:
            if kind == "sym" and val == "[":
                attr_depth += 1
            elif kind == "sym" and val == "]":
                attr_depth -= 1
            elif kind == "ident" and val in BANNED_ATTRS and prev in ("@[", "[", ",", "local", "scoped"):
                v.append((line, "attribute", f"{attr_open}{val}]"))
        last = val.rsplit(".", 1)[-1] if kind in ("ident", "qident") else val
        if kind in ("ident", "qident") and last in BANNED_IDENTS:
            v.append((line, "banned", f"{val}: {BANNED_IDENTS[last]}"))
        if kind in ("ident", "kw") and val in BANNED_KEYWORDS:
            if val == "partial" and allow_partial:
                continue
            if val == "opaque" and allow_opaque:
                continue
            if val in NOTATION_CMDS and not at_command_start(toks, idx):
                continue
            v.append((line, "construct", f"{val}: {BANNED_KEYWORDS[val]}"))
        # the lexer gives ":=" as two symbols
        if kind == "ident" and val == "native" and (prev in ("+", "-") or (
                nxt == ":" and idx + 2 < len(toks) and toks[idx + 2][1] == "=")):
            v.append((line, "banned", "decide +native / native := true: trusts compiled code"))
        if kind == "ident" and val == "set_option":
            if nxt.startswith(OPTION_DENY_PREFIXES) or nxt in OPTION_DENY:
                v.append((line, "option", f"set_option {nxt}"))
    return v, imports


def resolve(module, src_dirs):
    rel = module.replace(".", os.sep) + ".lean"
    for d in src_dirs:
        f = os.path.join(d, rel)
        if os.path.isfile(f):
            return f
    return None


def run(pol, repo):
    src_dirs = [os.path.join(repo, d) for d in pol["source_dirs"]]
    allowed = pol["allowed_external_imports"]
    allow_partial = set(pol.get("allow_partial_files", []))
    allow_opaque = set(pol.get("allow_opaque_files", []))
    # Reviewed exceptions are pinned to the file's SHA-256: any edit to the file voids the
    # exception, so the reviewed text is the only text the exception covers.
    reviewed = pol.get("reviewed_exceptions", {})
    used_exceptions = {}

    def external_ok(m):
        return any(m == p or m.startswith(p + ".") for p in allowed)

    files, violations, external = {}, [], set()
    seen = set()
    todo = [(m, "<policy root>") for m in pol["roots"]]
    while todo:
        mod, origin = todo.pop()
        if mod in seen:
            continue
        seen.add(mod)
        path = resolve(mod, src_dirs)
        if path is None:
            if external_ok(mod):
                external.add(mod)
            else:
                violations.append({"file": origin, "line": 0, "rule": "import",
                                   "detail": f"{mod} is neither a project module nor on the import allowlist"})
            continue
        rel = os.path.relpath(path, repo)
        with open(path, "rb") as f:
            data = f.read()
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            violations.append({"file": rel, "line": 0, "rule": "lex", "detail": "not UTF-8"})
            continue
        viol, imports = scan(text, rel in allow_partial, rel in allow_opaque)
        files[rel] = {"module": mod, "sha256": hashlib.sha256(data).hexdigest(),
                      "imports": [m for m, _ in imports]}
        exc = reviewed.get(rel)
        digest = files[rel]["sha256"]
        if exc is not None and exc.get("sha256") != digest:
            violations.append({"file": rel, "line": 0, "rule": "exception",
                               "detail": f"reviewed exception is pinned to {exc.get('sha256')}, file is now {digest}"})
            exc = None
        for line, rule, detail in viol:
            key = detail.split(":", 1)[0]
            if exc is not None and key in exc.get("allow", []) and rule != "lex":
                used_exceptions.setdefault(rel, []).append({"line": line, "rule": rule, "detail": detail})
                continue
            violations.append({"file": rel, "line": line, "rule": rule, "detail": detail})
        for m, line in imports:
            if resolve(m, src_dirs) is None and not external_ok(m):
                if exc is not None and f"import {m}" in exc.get("allow", []):
                    used_exceptions.setdefault(rel, []).append({"line": line, "rule": "import", "detail": f"import {m}"})
                    external.add(m)
                    continue
                violations.append({"file": rel, "line": line, "rule": "import",
                                   "detail": f"import {m} is outside the allowlist"})
            else:
                todo.append((m, rel))
    for rel, exc in reviewed.items():
        if rel in files and rel not in used_exceptions:
            violations.append({"file": rel, "line": 0, "rule": "exception",
                               "detail": "reviewed exception no longer needed; remove it from the policy"})
    return {"schema": "preflight/1", "ok": not violations, "files": dict(sorted(files.items())),
            "relaxations": [],
            "exceptions_used": used_exceptions,
            "external_imports": sorted(external), "violations": violations,
            "policy": pol}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("policy")
    ap.add_argument("--repo", default=os.getcwd())
    ap.add_argument("--out")
    a = ap.parse_args()
    with open(a.policy) as f:
        pol = json.load(f)
    report = run(pol, os.path.abspath(a.repo))
    js = json.dumps(report, indent=1, sort_keys=True) + "\n"
    if a.out:
        with open(a.out, "w") as f:
            f.write(js)
    for x in report["violations"]:
        print(f"preflight: {x['file']}:{x['line']}: {x['rule']}: {x['detail']}", file=sys.stderr)
    print(f"preflight: {len(report['files'])} files, {len(report['violations'])} violation(s)", file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
