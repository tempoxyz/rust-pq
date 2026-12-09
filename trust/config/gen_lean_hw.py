#!/usr/bin/env python3
"""Write config/lean-hw.json and the module roots of config/lean-hw.preflight.json for rust-pq lean-hw/.

Theorem roots: every entry of scripts/lean-headline-theorems.txt (common, hw and hw-constructive);
the two hw-constructive theorems are held to [propext, Quot.sound] (axiom_bounds), as
scripts/check-lean-axioms.sh does. Speclock imports the modules check-lean-axioms.sh exports from.
Preflight roots: the speclock imports; preflight follows their imports transitively, so it scans
every file the headline theorems and witnesses are built from (--all-modules: every module of every
lean_lib in lean-hw/lakefile.toml, for an informational scan of the whole tree, written to
trust/out/lean-hw.preflight-alltree.policy.json).
Reviewed exceptions are kept from the existing policy (review_exceptions.py writes them).
"""
import json, os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
RPQ = os.path.dirname(os.path.dirname(HERE))
HW = os.path.join(RPQ, "lean-hw")

IMPORTS = ["Slhdsa.Theorems", "Slhdsa.ApiTheorems", "Slhdsa.EncodingTheorems", "Slhdsa.Compat128",
           "Slhdsa.AdapterTheorems", "Ct.Theorems", "Ct.ShakeEncoding", "Ct.ShakeSets",
           "Ct.Sets.Sha2_128s", "Ct.Sets.Sha2_128f", "Ct.Sets.Sha2_192s", "Ct.Sets.Sha2_192f",
           "Ct.Sets.Sha2_256s", "Ct.Sets.Sha2_256f",
           "Slhdsa.Proofs.ChainTop", "Slhdsa.Proofs.CompressTop", "Slhdsa.Proofs.Compress512Top",
           "SpecWitness", "SpecWitnessHw"]


def libs():
    out, cur = [], None
    for line in open(os.path.join(HW, "lakefile.toml")):
        line = line.strip()
        if line == "[[lean_lib]]":
            cur = {"src": "."}
            out.append(cur)
        elif line.startswith("[") :
            cur = None
        elif cur is not None:
            m = re.match(r'(name|srcDir)\s*=\s*"([^"]*)"', line)
            if m:
                cur["name" if m.group(1) == "name" else "src"] = m.group(2)
    return out


def modules(lib):
    base = os.path.normpath(os.path.join(HW, lib["src"]))
    name = lib["name"]
    mods = []
    if os.path.isfile(os.path.join(base, name + ".lean")):
        mods.append(name)
    d = os.path.join(base, name)
    for root, dirs, files in os.walk(d):
        dirs[:] = [x for x in dirs if x != ".lake"]
        for f in files:
            if f.endswith(".lean"):
                rel = os.path.relpath(os.path.join(root, f), base)[:-5]
                mods.append(rel.replace(os.sep, "."))
    return mods


def hw_root_modules(names):
    """Modules of lean-hw/ (outside lean/) that declare one of the hw roots: claim modules, whose
    unused theorems speclock adds to the roots (root_modules)."""
    last = {n.split(".")[-1] for n in names}
    found, seen = [], set()
    for l in libs():
        if l["name"] in ("TrustGoal", "SpecWitness", "SpecWitnessHw") or l["src"].startswith("../"):
            continue
        base = os.path.normpath(os.path.join(HW, l["src"]))
        for m in modules(l):
            src = open(os.path.join(base, m.replace(".", os.sep) + ".lean")).read()
            hits = {x for x in last if re.search(r"^theorem " + re.escape(x) + r"\b", src, re.M)}
            if hits:
                found.append(m)
                seen |= hits
    missing = last - seen
    if missing:
        sys.exit(f"gen_lean_hw: no module declares {sorted(missing)}")
    return found


def main():
    scopes = {}
    for raw in open(os.path.join(RPQ, "scripts", "lean-headline-theorems.txt")):
        line = raw.strip()
        if line and not line.startswith("#"):
            s, n = line.split()
            scopes.setdefault(s, []).append(n)
    roots = scopes["common"] + scopes["hw"] + scopes["hw-constructive"]
    names = [l["name"] for l in libs() if l["name"] not in ("TrustGoal", "SpecWitness", "SpecWitnessHw")]
    lean_cfg = json.load(open(os.path.join(HERE, "lean.json")))
    cfg = {"imports": IMPORTS, "project_prefixes": sorted(names), "roots": roots,
           "root_modules": sorted(set(lean_cfg["root_modules"]) | set(hw_root_modules(set(roots) - set(lean_cfg["roots"])))),
           "witness_prefix": "Witness",
           # CPU feature flags (opaque Bools in Arm.lean): hw witnesses hold for some value of them
           "opaque_premises": ["Arm.haveSha2", "Arm.haveSha512"],
           "axiom_bounds": {n: ["Quot.sound", "propext"] for n in scopes["hw-constructive"]}}
    # Reviewed success-shape exceptions (shape_review.py) carry over from lean.json.
    for k in ("shape_allow", "shape_enforce"):
        if k in lean_cfg:
            cfg[k] = lean_cfg[k]
    json.dump(cfg, open(os.path.join(HERE, "lean-hw.json"), "w"), indent=1)
    # preflight follows imports from the speclock imports (the headline closure and the witnesses);
    # --all-modules scans every module of every library instead (informational: most are outside the claim)
    if "--all-modules" in sys.argv:
        pmods = sorted({m for l in libs() if l["name"] not in ("TrustGoal", "SpecWitness", "SpecWitnessHw")
                        for m in modules(l)} | {"SpecWitness", "SpecWitnessHw"})
    else:
        pmods = sorted(IMPORTS)
    pp = os.path.join(HERE, "lean-hw.preflight.json")
    base = json.load(open(pp)) if os.path.exists(pp) else json.load(open(os.path.join(HERE, "lean.preflight.json")))
    base["roots"] = pmods
    base["source_dirs"] = [".", "../lean", "../trust", "../trust/witnesses"]
    if not os.path.exists(pp):
        base["reviewed_exceptions"] = {}
    if "--all-modules" in sys.argv:
        # the informational policy goes to trust/out/, never over the committed one
        pp = os.path.join(os.path.dirname(HERE), "out", "lean-hw.preflight-alltree.policy.json")
        os.makedirs(os.path.dirname(pp), exist_ok=True)
    json.dump(base, open(pp, "w"), indent=1, sort_keys=True)
    print(f"lean-hw: {len(roots)} theorem roots, {len(names)} libraries, {len(pmods)} preflight module roots")


if __name__ == "__main__":
    sys.exit(main())
