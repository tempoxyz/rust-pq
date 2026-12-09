#!/usr/bin/env python3
"""Write the reviewed success-shape exceptions (shape_allow) and shape_enforce into config/lean.json
and config/lean-hw.json.

A top-level theorem should conclude "the function returns the specified value, or fails"; a
theorem that takes "f returns ok" as a hypothesis says nothing about inputs where f fails. Each
root that does is listed here with the reason and, where the tree has them, the theorems that
show the assumed call returns on every input (discharged_by). speclock checks every named
theorem exists, takes no such hypothesis itself, and uses only the allowed axioms.
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
SETS = ["sha2_128s", "sha2_128f", "sha2_192s", "sha2_192f", "sha2_256s", "sha2_256f"]


def entries():
    e = {}
    for s in SETS:
        P = f"slhdsa.{s}"
        T = f"Totality.{s}"
        kg = "consequence for keys from key generation; key generation returns on every input"
        e[f"{P}.keygen_keyOk"] = {"reason": f"{kg} (keygen_correct is total)",
                                  "discharged_by": [f"{P}.keygen_correct"]}
        e[f"{P}.api_keygen_keyOk"] = {"reason": f"{kg} (api_keygen_correct is total)",
                                      "discharged_by": [f"{P}.api_keygen_correct"]}
        for n, d in [("complete", "keygen_correct"), ("complete_internal", "keygen_correct"),
                     ("api_complete_sign", "api_keygen_correct"),
                     ("api_complete_sign_deterministic", "api_keygen_correct")]:
            e[f"{P}.{n}"] = {"reason": "sign-then-verify for keys from key generation; key generation returns on "
                                       "every input, and the conclusion itself proves signing and verification return",
                             "discharged_by": [f"{P}.{d}"]}
        for n, d in [("pkcs8_decode_encode", "pkcs8_encode_correct"), ("pkcs8_encode_injective", "pkcs8_encode_correct"),
                     ("spki_decode_encode", "spki_encode_correct"), ("spki_encode_injective", "spki_encode_correct")]:
            e[f"{P}.{n}"] = {"reason": "property of the encoder's output; the encoder returns on every input",
                             "discharged_by": [f"{P}.{d}"]}
        C = f"Ct.Theorems.{s}"
        pk = f"{P}.api_public_key_correct"
        tr = "trace statement about a run that returned; the public key and the instrumented run return on every input with room for the message"
        e[f"{C}.sign_simulated"] = {"reason": tr, "discharged_by": [pk, f"{T}.sign_run"]}
        e[f"{C}.sign_two_runs"] = {"reason": tr, "discharged_by": [pk, f"{T}.sign_run"]}
        e[f"{C}.slh_sign_simulated"] = {"reason": tr, "discharged_by": [pk, f"{T}.slh_sign_run"]}
        e[f"{C}.sign_deterministic_simulated"] = {"reason": tr, "discharged_by": [pk, f"{T}.sign_deterministic_run"]}
        e[f"{C}.slh_sign_internal_simulated"] = {"reason": tr, "discharged_by": [pk, f"{T}.slh_sign_internal_run"]}
    gen = ("parameter-generic trace lemma about a run that returned; for each of the six parameter sets the "
           "instrumented run returns on every input with room for the message")
    for n, f in [("api_sign", "sign_run"), ("api_sign_deterministic", "sign_deterministic_run"),
                 ("sign_internal", "slh_sign_internal_run"), ("slh_sign", "slh_sign_run")]:
        e[f"Ct.Sign.{n}"] = {"reason": gen, "discharged_by": [f"Totality.{s}.{f}" for s in SETS]}
    e["slhdsa.compat128.keygen_keyOk"] = {"reason": "consequence for keys from key generation; key generation returns on every input",
                                          "discharged_by": ["slhdsa.compat128.keygen_correct"]}
    e["slhdsa.compat128.api_keygen_keyOk"] = {"reason": "consequence for keys from key generation; key generation returns on every input",
                                              "discharged_by": ["slhdsa.compat128.api_keygen_correct"]}
    return e


def main():
    e = entries()
    for f in ["lean.json", "lean-hw.json"]:
        p = os.path.join(HERE, f)
        cfg = json.load(open(p))
        roots = set(cfg["roots"]) if isinstance(cfg["roots"], list) else None
        cfg["shape_allow"] = {k: v for k, v in sorted(e.items())}
        cfg["shape_enforce"] = True
        json.dump(cfg, open(p, "w"), indent=1)
        print(f, len(e), "shape_allow entries")


if __name__ == "__main__":
    main()
