"""Relaxations: every switch that weakens what a trust run checks, and how a run records them.

A run that used any of these is not a verified run. Each tool writes the relaxations it saw into
its own report ("relaxations": [...]); receipt.py collects them, adds the ones in its own
environment, and marks the receipt "tainted" with the reasons. A tainted receipt never verifies.
A report without a "relaxations" field is treated as tainted too (it was written by a tool that
does not record them), so removing the recording cannot hide a relaxation.

Each relaxation is {"kind": "env" | "flag", "name": ..., "value": ..., "effect": ...}.
"""
import os

# environment variables: name -> (predicate on the value, or None when unset, -> relaxing?, effect)
ENV = {
    "TRUST_SANDBOX": (lambda v: v is not None and v != "on",
                      "builds ran without bubblewrap (sandbox.sh)"),
    "TRUST_NO_SANDBOX": (lambda v: bool(v),
                         "kernel replay ran its export and checkers without bubblewrap"),
    "SPECLOCK_NO_SANDBOX": (lambda v: bool(v),
                            "spec-surface extraction ran without bubblewrap"),
    "TRUST_SECCOMP": (lambda v: v is not None and v != "on",
                      "second sandbox tier (seccomp and Landlock) switched off"),
}


def env_relaxations(names=None, environ=None):
    environ = os.environ if environ is None else environ
    out = []
    for name in sorted(names or ENV):
        pred, effect = ENV[name]
        v = environ.get(name)
        if pred(v):
            out.append({"kind": "env", "name": name, "value": v, "effect": effect})
    return out


def flag(name, value, effect):
    return {"kind": "flag", "name": name, "value": value, "effect": effect}


def reasons(step, report):
    """Taint reasons a step's report contributes ([] when it recorded none)."""
    if report is None:
        return []
    if "relaxations" not in report:
        return [f"{step}: report does not record relaxations (written by a tool that does not track them)"]
    out = []
    for r in report["relaxations"]:
        v = "" if r.get("value") in (None, True) else f"={r['value']}"
        out.append(f"{step}: {r['kind']} {r['name']}{v}: {r.get('effect', '')}")
    return out
