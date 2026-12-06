import Spec.ArmVerifyLength
namespace LinkedAppleVerifyLength
open Spec.ArmVerifyLength
set_option maxRecDepth 65536
set_option maxHeartbeats 0
-- Mach-O SHA-256 44a50e8874d855c8dc02c150a202a882213d283eccb0f8cd0648db9366dbcbe8
def shake_128s_path : Path := ⟨0x1000c6384, 0x100122260, [16, 0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 7, 0, 0, 0, 9, 0, 0, 0, 12, 0, 0, 0, 14, 0, 0, 0],
  [(0x1000c6384,0xaa0403e5), (0x1000c6388,0xaa0303e4), (0x1000c638c,0xaa0203e3), (0x1000c6390,0xaa0103e2), (0x1000c6394,0xaa0003e1), (0x1000c6398,0x900002e0), (0x1000c639c,0x91098000), (0x1000c63a0,0x52800406), (0x1000c63a4,0x17ffbe04), (0x1000b5bb4,0xd10543ff), (0x1000b5bb8,0xa90f6ffc), (0x1000b5bbc,0xa91067fa), (0x1000b5bc0,0xa9115ff8), (0x1000b5bc4,0xa91257f6), (0x1000b5bc8,0xa9134ff4), (0x1000b5bcc,0xa9147bfd), (0x1000b5bd0,0x910503fd), (0x1000b5bd4,0xaa0403f6), (0x1000b5bd8,0xf9400018), (0x1000b5bdc,0x2943e415), (0x1000b5be0,0x1b156733), (0x1000b5be4,0x2942f009), (0x1000b5be8,0xa90383e9), (0x1000b5bec,0x8b180788), (0x1000b5bf0,0x91000d1b), (0x1000b5bf4,0x9b094f68), (0x1000b5bf8,0x9b086308)],
  (0x1000b5bfc,0xeb08009f), (0x1000b5c00,0x54001341),
  [(0x1000b5e68,0x52800000), (0x1000b5e6c,0xa9547bfd), (0x1000b5e70,0xa9534ff4), (0x1000b5e74,0xa95257f6), (0x1000b5e78,0xa9515ff8), (0x1000b5e7c,0xa95067fa), (0x1000b5e80,0xa94f6ffc), (0x1000b5e84,0x910543ff), (0x1000b5e88,0xd65f03c0)]⟩
theorem shake_128s_params : shake_128s_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_128s := by decide
theorem shake_128s_checked : inspect shake_128s_path = some ⟨Spec.shake_128s.sigBytes,0x1000b5c04,false⟩ := by decide
theorem shake_128s_validEdge : execute shake_128s_path Spec.shake_128s.sigBytes = some (.continued 0x1000b5c04) :=
  acceptedEdge shake_128s_checked (by decide)
def shake_128s_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_128s_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_128s msg sig pk value :=
  toVerifyTrace shake_128s_checked msg sig pk value actual
def shake_128s_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_128s.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_128s msg sig pk false :=
  shake_128s_trace msg sig pk false (rejects shake_128s_checked sig fits bad)

def shake_128s_toHash : List (Nat × Nat) := [(0x1000b5c04,0xf1003cdf), (0x1000b5c08,0x54001569), (0x1000b5c0c,0xf1007cdf), (0x1000b5c10,0x540015e9), (0x1000b5c14,0xf1003edf), (0x1000b5c18,0x54001669), (0x1000b5c1c,0xaa0303f7), (0x1000b5c20,0xaa0203ea), (0x1000b5c24,0xaa0103e4), (0x1000b5c28,0xaa0503e3), (0x1000b5c2c,0xa9c12069), (0x1000b5c30,0xa90227e8), (0x1000b5c34,0x910123e8), (0x1000b5c38,0xf94023f4), (0x1000b5c3c,0xaa1403e0), (0x1000b5c40,0xaa1703e1), (0x1000b5c44,0xaa0503fa), (0x1000b5c48,0xaa0503e2), (0x1000b5c4c,0xaa0a03e5), (0x1000b5c50,0x94000766)]
theorem shake_128s_hashCall : hashCall shake_128s_path Spec.shake_128s.n Spec.shake_128s.sigBytes
    0x1000b79e8 shake_128s_toHash = some (expectedCall Spec.shake_128s.n) := by decide
theorem shake_128s_digestPremise {call}
    (actual : hashCall shake_128s_path Spec.shake_128s.n Spec.shake_128s.sigBytes 0x1000b79e8 shake_128s_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_128s.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_128s.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_128s sig pk)
      digest = Spec.Hmsg Spec.shake_128s (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_128s (sig.take Spec.shake_128s.n)
      (Spec.block Spec.shake_128s pk 0) (Spec.block Spec.shake_128s pk 1) msg :=
  digestPremise shake_128s_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

theorem wrongLengthSource : inspect { shake_128s_path with before := shake_128s_path.before.map (fun (pc,w) => (pc,if pc = 0x1000c6388 then 0xaa0203e4 else w)) } ≠
    some ⟨Spec.shake_128s.sigBytes,0x1000b5c04,false⟩ := by decide
theorem wrongSizeArithmetic : inspect { shake_128s_path with before := shake_128s_path.before.map (fun (pc,w) => (pc,if w = 0x91000d1b then 0x9100111b else w)) } ≠
    some ⟨Spec.shake_128s.sigBytes,0x1000b5c04,false⟩ := by decide
theorem reversedGuard : inspect { shake_128s_path with branch := (0x1000b5c00,0x54001340) } ≠
    some ⟨Spec.shake_128s.sigBytes,0x1000b5c04,false⟩ := by decide
theorem acceptsMalformed : inspect { shake_128s_path with reject := shake_128s_path.reject.map (fun (pc,w) => (pc,if w = 0x52800000 then 0x52800020 else w)) } ≠
    some ⟨Spec.shake_128s.sigBytes,0x1000b5c04,false⟩ := by decide
theorem wrongHashArgument : hashCall shake_128s_path 16 Spec.shake_128s.sigBytes 0x1000b79e8
    (shake_128s_toHash.map (fun (pc,w) => (pc,if w == 0xaa1703e1 then 0xaa1603e1 else w)))
    ≠ some (expectedCall 16) := by decide
theorem wrongHashTarget : hashCall shake_128s_path 16 Spec.shake_128s.sigBytes 0x1000b79e8
    (shake_128s_toHash.map (fun (pc,w) => (pc,if pc = 0x1000b5c50 then 0x94000767 else w)))
    ≠ some (expectedCall 16) := by decide
def shake_128f_path : Path := ⟨0x1000c7a3c, 0x1001222b0, [16, 0, 0, 0, 0, 0, 0, 0, 34, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 22, 0, 0, 0, 3, 0, 0, 0, 6, 0, 0, 0, 33, 0, 0, 0],
  [(0x1000c7a3c,0xaa0403e5), (0x1000c7a40,0xaa0303e4), (0x1000c7a44,0xaa0203e3), (0x1000c7a48,0xaa0103e2), (0x1000c7a4c,0xaa0003e1), (0x1000c7a50,0xf00002c0), (0x1000c7a54,0x910ac000), (0x1000c7a58,0x52800406), (0x1000c7a5c,0x17ffb856), (0x1000b5bb4,0xd10543ff), (0x1000b5bb8,0xa90f6ffc), (0x1000b5bbc,0xa91067fa), (0x1000b5bc0,0xa9115ff8), (0x1000b5bc4,0xa91257f6), (0x1000b5bc8,0xa9134ff4), (0x1000b5bcc,0xa9147bfd), (0x1000b5bd0,0x910503fd), (0x1000b5bd4,0xaa0403f6), (0x1000b5bd8,0xf9400018), (0x1000b5bdc,0x2943e415), (0x1000b5be0,0x1b156733), (0x1000b5be4,0x2942f009), (0x1000b5be8,0xa90383e9), (0x1000b5bec,0x8b180788), (0x1000b5bf0,0x91000d1b), (0x1000b5bf4,0x9b094f68), (0x1000b5bf8,0x9b086308)],
  (0x1000b5bfc,0xeb08009f), (0x1000b5c00,0x54001341),
  [(0x1000b5e68,0x52800000), (0x1000b5e6c,0xa9547bfd), (0x1000b5e70,0xa9534ff4), (0x1000b5e74,0xa95257f6), (0x1000b5e78,0xa9515ff8), (0x1000b5e7c,0xa95067fa), (0x1000b5e80,0xa94f6ffc), (0x1000b5e84,0x910543ff), (0x1000b5e88,0xd65f03c0)]⟩
theorem shake_128f_params : shake_128f_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_128f := by decide
theorem shake_128f_checked : inspect shake_128f_path = some ⟨Spec.shake_128f.sigBytes,0x1000b5c04,false⟩ := by decide
theorem shake_128f_validEdge : execute shake_128f_path Spec.shake_128f.sigBytes = some (.continued 0x1000b5c04) :=
  acceptedEdge shake_128f_checked (by decide)
def shake_128f_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_128f_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_128f msg sig pk value :=
  toVerifyTrace shake_128f_checked msg sig pk value actual
def shake_128f_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_128f.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_128f msg sig pk false :=
  shake_128f_trace msg sig pk false (rejects shake_128f_checked sig fits bad)

def shake_128f_toHash : List (Nat × Nat) := [(0x1000b5c04,0xf1003cdf), (0x1000b5c08,0x54001569), (0x1000b5c0c,0xf1007cdf), (0x1000b5c10,0x540015e9), (0x1000b5c14,0xf1003edf), (0x1000b5c18,0x54001669), (0x1000b5c1c,0xaa0303f7), (0x1000b5c20,0xaa0203ea), (0x1000b5c24,0xaa0103e4), (0x1000b5c28,0xaa0503e3), (0x1000b5c2c,0xa9c12069), (0x1000b5c30,0xa90227e8), (0x1000b5c34,0x910123e8), (0x1000b5c38,0xf94023f4), (0x1000b5c3c,0xaa1403e0), (0x1000b5c40,0xaa1703e1), (0x1000b5c44,0xaa0503fa), (0x1000b5c48,0xaa0503e2), (0x1000b5c4c,0xaa0a03e5), (0x1000b5c50,0x94000766)]
theorem shake_128f_hashCall : hashCall shake_128f_path Spec.shake_128f.n Spec.shake_128f.sigBytes
    0x1000b79e8 shake_128f_toHash = some (expectedCall Spec.shake_128f.n) := by decide
theorem shake_128f_digestPremise {call}
    (actual : hashCall shake_128f_path Spec.shake_128f.n Spec.shake_128f.sigBytes 0x1000b79e8 shake_128f_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_128f.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_128f.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_128f sig pk)
      digest = Spec.Hmsg Spec.shake_128f (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_128f (sig.take Spec.shake_128f.n)
      (Spec.block Spec.shake_128f pk 0) (Spec.block Spec.shake_128f pk 1) msg :=
  digestPremise shake_128f_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

def shake_192s_path : Path := ⟨0x1000bedb0, 0x100121da0, [24, 0, 0, 0, 0, 0, 0, 0, 39, 0, 0, 0, 0, 0, 0, 0, 63, 0, 0, 0, 7, 0, 0, 0, 9, 0, 0, 0, 14, 0, 0, 0, 17, 0, 0, 0],
  [(0x1000bedb0,0xaa0403e5), (0x1000bedb4,0xaa0303e4), (0x1000bedb8,0xaa0203e3), (0x1000bedbc,0xaa0103e2), (0x1000bedc0,0xaa0003e1), (0x1000bedc4,0xf0000300), (0x1000bedc8,0x91368000), (0x1000bedcc,0x52800606), (0x1000bedd0,0x17ffdc6b), (0x1000b5f7c,0xd10403ff), (0x1000b5f80,0xa90a6ffc), (0x1000b5f84,0xa90b67fa), (0x1000b5f88,0xa90c5ff8), (0x1000b5f8c,0xa90d57f6), (0x1000b5f90,0xa90e4ff4), (0x1000b5f94,0xa90f7bfd), (0x1000b5f98,0x9103c3fd), (0x1000b5f9c,0xaa0403f7), (0x1000b5fa0,0xf9400016), (0x1000b5fa4,0x2943e019), (0x1000b5fa8,0x1b19631b), (0x1000b5fac,0x2942cc08), (0x1000b5fb0,0x8b160669), (0x1000b5fb4,0x91000d29), (0x1000b5fb8,0x9b086d28), (0x1000b5fbc,0x9b085ac8)],
  (0x1000b5fc0,0xeb08009f), (0x1000b5fc4,0x54000e61),
  [(0x1000b6190,0x52800000), (0x1000b6194,0xa94f7bfd), (0x1000b6198,0xa94e4ff4), (0x1000b619c,0xa94d57f6), (0x1000b61a0,0xa94c5ff8), (0x1000b61a4,0xa94b67fa), (0x1000b61a8,0xa94a6ffc), (0x1000b61ac,0x910403ff), (0x1000b61b0,0xd65f03c0)]⟩
theorem shake_192s_params : shake_192s_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_192s := by decide
theorem shake_192s_checked : inspect shake_192s_path = some ⟨Spec.shake_192s.sigBytes,0x1000b5fc8,false⟩ := by decide
theorem shake_192s_validEdge : execute shake_192s_path Spec.shake_192s.sigBytes = some (.continued 0x1000b5fc8) :=
  acceptedEdge shake_192s_checked (by decide)
def shake_192s_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_192s_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_192s msg sig pk value :=
  toVerifyTrace shake_192s_checked msg sig pk value actual
def shake_192s_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_192s.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_192s msg sig pk false :=
  shake_192s_trace msg sig pk false (rejects shake_192s_checked sig fits bad)

def shake_192s_toHash : List (Nat × Nat) := [(0x1000b5fc8,0xf1005cdf), (0x1000b5fcc,0x54000f49), (0x1000b5fd0,0xf100bcdf), (0x1000b5fd4,0x54000fc9), (0x1000b5fd8,0xf1005eff), (0x1000b5fdc,0x54001049), (0x1000b5fe0,0xaa0503f4), (0x1000b5fe4,0xaa0303fc), (0x1000b5fe8,0xaa0203e5), (0x1000b5fec,0xaa0103e4), (0x1000b5ff0,0xaa0003f5), (0x1000b5ff4,0x910063e8), (0x1000b5ff8,0x91006283), (0x1000b5ffc,0xaa1c03e1), (0x1000b6000,0xaa1403e2), (0x1000b6004,0x940006d0)]
theorem shake_192s_hashCall : hashCall shake_192s_path Spec.shake_192s.n Spec.shake_192s.sigBytes
    0x1000b7b44 shake_192s_toHash = some (expectedCall Spec.shake_192s.n) := by decide
theorem shake_192s_digestPremise {call}
    (actual : hashCall shake_192s_path Spec.shake_192s.n Spec.shake_192s.sigBytes 0x1000b7b44 shake_192s_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_192s.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_192s.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_192s sig pk)
      digest = Spec.Hmsg Spec.shake_192s (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_192s (sig.take Spec.shake_192s.n)
      (Spec.block Spec.shake_192s pk 0) (Spec.block Spec.shake_192s pk 1) msg :=
  digestPremise shake_192s_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

def shake_192f_path : Path := ⟨0x1000c0f24, 0x100121e30, [24, 0, 0, 0, 0, 0, 0, 0, 42, 0, 0, 0, 0, 0, 0, 0, 66, 0, 0, 0, 22, 0, 0, 0, 3, 0, 0, 0, 8, 0, 0, 0, 33, 0, 0, 0],
  [(0x1000c0f24,0xaa0403e5), (0x1000c0f28,0xaa0303e4), (0x1000c0f2c,0xaa0203e3), (0x1000c0f30,0xaa0103e2), (0x1000c0f34,0xaa0003e1), (0x1000c0f38,0xb0000300), (0x1000c0f3c,0x9138c000), (0x1000c0f40,0x52800606), (0x1000c0f44,0x17ffd40e), (0x1000b5f7c,0xd10403ff), (0x1000b5f80,0xa90a6ffc), (0x1000b5f84,0xa90b67fa), (0x1000b5f88,0xa90c5ff8), (0x1000b5f8c,0xa90d57f6), (0x1000b5f90,0xa90e4ff4), (0x1000b5f94,0xa90f7bfd), (0x1000b5f98,0x9103c3fd), (0x1000b5f9c,0xaa0403f7), (0x1000b5fa0,0xf9400016), (0x1000b5fa4,0x2943e019), (0x1000b5fa8,0x1b19631b), (0x1000b5fac,0x2942cc08), (0x1000b5fb0,0x8b160669), (0x1000b5fb4,0x91000d29), (0x1000b5fb8,0x9b086d28), (0x1000b5fbc,0x9b085ac8)],
  (0x1000b5fc0,0xeb08009f), (0x1000b5fc4,0x54000e61),
  [(0x1000b6190,0x52800000), (0x1000b6194,0xa94f7bfd), (0x1000b6198,0xa94e4ff4), (0x1000b619c,0xa94d57f6), (0x1000b61a0,0xa94c5ff8), (0x1000b61a4,0xa94b67fa), (0x1000b61a8,0xa94a6ffc), (0x1000b61ac,0x910403ff), (0x1000b61b0,0xd65f03c0)]⟩
theorem shake_192f_params : shake_192f_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_192f := by decide
theorem shake_192f_checked : inspect shake_192f_path = some ⟨Spec.shake_192f.sigBytes,0x1000b5fc8,false⟩ := by decide
theorem shake_192f_validEdge : execute shake_192f_path Spec.shake_192f.sigBytes = some (.continued 0x1000b5fc8) :=
  acceptedEdge shake_192f_checked (by decide)
def shake_192f_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_192f_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_192f msg sig pk value :=
  toVerifyTrace shake_192f_checked msg sig pk value actual
def shake_192f_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_192f.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_192f msg sig pk false :=
  shake_192f_trace msg sig pk false (rejects shake_192f_checked sig fits bad)

def shake_192f_toHash : List (Nat × Nat) := [(0x1000b5fc8,0xf1005cdf), (0x1000b5fcc,0x54000f49), (0x1000b5fd0,0xf100bcdf), (0x1000b5fd4,0x54000fc9), (0x1000b5fd8,0xf1005eff), (0x1000b5fdc,0x54001049), (0x1000b5fe0,0xaa0503f4), (0x1000b5fe4,0xaa0303fc), (0x1000b5fe8,0xaa0203e5), (0x1000b5fec,0xaa0103e4), (0x1000b5ff0,0xaa0003f5), (0x1000b5ff4,0x910063e8), (0x1000b5ff8,0x91006283), (0x1000b5ffc,0xaa1c03e1), (0x1000b6000,0xaa1403e2), (0x1000b6004,0x940006d0)]
theorem shake_192f_hashCall : hashCall shake_192f_path Spec.shake_192f.n Spec.shake_192f.sigBytes
    0x1000b7b44 shake_192f_toHash = some (expectedCall Spec.shake_192f.n) := by decide
theorem shake_192f_digestPremise {call}
    (actual : hashCall shake_192f_path Spec.shake_192f.n Spec.shake_192f.sigBytes 0x1000b7b44 shake_192f_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_192f.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_192f.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_192f sig pk)
      digest = Spec.Hmsg Spec.shake_192f (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_192f (sig.take Spec.shake_192f.n)
      (Spec.block Spec.shake_192f pk 0) (Spec.block Spec.shake_192f pk 1) msg :=
  digestPremise shake_192f_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

def shake_256s_path : Path := ⟨0x1000c7c64, 0x1001222d8, [32, 0, 0, 0, 0, 0, 0, 0, 47, 0, 0, 0, 0, 0, 0, 0, 64, 0, 0, 0, 8, 0, 0, 0, 8, 0, 0, 0, 14, 0, 0, 0, 22, 0, 0, 0],
  [(0x1000c7c64,0xaa0403e5), (0x1000c7c68,0xaa0303e4), (0x1000c7c6c,0xaa0203e3), (0x1000c7c70,0xaa0103e2), (0x1000c7c74,0xaa0003e1), (0x1000c7c78,0xf00002c0), (0x1000c7c7c,0x910b6000), (0x1000c7c80,0x52800806), (0x1000c7c84,0x17ffb97c), (0x1000b6274,0xd10443ff), (0x1000b6278,0xa90b6ffc), (0x1000b627c,0xa90c67fa), (0x1000b6280,0xa90d5ff8), (0x1000b6284,0xa90e57f6), (0x1000b6288,0xa90f4ff4), (0x1000b628c,0xa9107bfd), (0x1000b6290,0x910403fd), (0x1000b6294,0xaa0403f7), (0x1000b6298,0xf9400016), (0x1000b629c,0x2943e019), (0x1000b62a0,0x1b19631b), (0x1000b62a4,0x2942cc08), (0x1000b62a8,0x8b160669), (0x1000b62ac,0x91000d29), (0x1000b62b0,0x9b086d28), (0x1000b62b4,0x9b085ac8)],
  (0x1000b62b8,0xeb08009f), (0x1000b62bc,0x54000e21),
  [(0x1000b6480,0x52800000), (0x1000b6484,0xa9507bfd), (0x1000b6488,0xa94f4ff4), (0x1000b648c,0xa94e57f6), (0x1000b6490,0xa94d5ff8), (0x1000b6494,0xa94c67fa), (0x1000b6498,0xa94b6ffc), (0x1000b649c,0x910443ff), (0x1000b64a0,0xd65f03c0)]⟩
theorem shake_256s_params : shake_256s_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_256s := by decide
theorem shake_256s_checked : inspect shake_256s_path = some ⟨Spec.shake_256s.sigBytes,0x1000b62c0,false⟩ := by decide
theorem shake_256s_validEdge : execute shake_256s_path Spec.shake_256s.sigBytes = some (.continued 0x1000b62c0) :=
  acceptedEdge shake_256s_checked (by decide)
def shake_256s_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_256s_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_256s msg sig pk value :=
  toVerifyTrace shake_256s_checked msg sig pk value actual
def shake_256s_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_256s.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_256s msg sig pk false :=
  shake_256s_trace msg sig pk false (rejects shake_256s_checked sig fits bad)

def shake_256s_toHash : List (Nat × Nat) := [(0x1000b62c0,0xf1007cdf), (0x1000b62c4,0x54000f09), (0x1000b62c8,0xf100fcdf), (0x1000b62cc,0x54000f89), (0x1000b62d0,0xf1007eff), (0x1000b62d4,0x54001009), (0x1000b62d8,0xaa0503f4), (0x1000b62dc,0xaa0303fc), (0x1000b62e0,0xaa0203e5), (0x1000b62e4,0xaa0103e4), (0x1000b62e8,0xaa0003f5), (0x1000b62ec,0x910063e8), (0x1000b62f0,0x91008283), (0x1000b62f4,0xaa1c03e1), (0x1000b62f8,0xaa1403e2), (0x1000b62fc,0x94000669)]
theorem shake_256s_hashCall : hashCall shake_256s_path Spec.shake_256s.n Spec.shake_256s.sigBytes
    0x1000b7ca0 shake_256s_toHash = some (expectedCall Spec.shake_256s.n) := by decide
theorem shake_256s_digestPremise {call}
    (actual : hashCall shake_256s_path Spec.shake_256s.n Spec.shake_256s.sigBytes 0x1000b7ca0 shake_256s_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_256s.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_256s.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_256s sig pk)
      digest = Spec.Hmsg Spec.shake_256s (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_256s (sig.take Spec.shake_256s.n)
      (Spec.block Spec.shake_256s pk 0) (Spec.block Spec.shake_256s pk 1) msg :=
  digestPremise shake_256s_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

def shake_256f_path : Path := ⟨0x1000befd8, 0x100121dc8, [32, 0, 0, 0, 0, 0, 0, 0, 49, 0, 0, 0, 0, 0, 0, 0, 68, 0, 0, 0, 17, 0, 0, 0, 4, 0, 0, 0, 9, 0, 0, 0, 35, 0, 0, 0],
  [(0x1000befd8,0xaa0403e5), (0x1000befdc,0xaa0303e4), (0x1000befe0,0xaa0203e3), (0x1000befe4,0xaa0103e2), (0x1000befe8,0xaa0003e1), (0x1000befec,0xf0000300), (0x1000beff0,0x91372000), (0x1000beff4,0x52800806), (0x1000beff8,0x17ffdc9f), (0x1000b6274,0xd10443ff), (0x1000b6278,0xa90b6ffc), (0x1000b627c,0xa90c67fa), (0x1000b6280,0xa90d5ff8), (0x1000b6284,0xa90e57f6), (0x1000b6288,0xa90f4ff4), (0x1000b628c,0xa9107bfd), (0x1000b6290,0x910403fd), (0x1000b6294,0xaa0403f7), (0x1000b6298,0xf9400016), (0x1000b629c,0x2943e019), (0x1000b62a0,0x1b19631b), (0x1000b62a4,0x2942cc08), (0x1000b62a8,0x8b160669), (0x1000b62ac,0x91000d29), (0x1000b62b0,0x9b086d28), (0x1000b62b4,0x9b085ac8)],
  (0x1000b62b8,0xeb08009f), (0x1000b62bc,0x54000e21),
  [(0x1000b6480,0x52800000), (0x1000b6484,0xa9507bfd), (0x1000b6488,0xa94f4ff4), (0x1000b648c,0xa94e57f6), (0x1000b6490,0xa94d5ff8), (0x1000b6494,0xa94c67fa), (0x1000b6498,0xa94b6ffc), (0x1000b649c,0x910443ff), (0x1000b64a0,0xd65f03c0)]⟩
theorem shake_256f_params : shake_256f_path.params = Spec.ArmKeygen.parameterBytes Spec.shake_256f := by decide
theorem shake_256f_checked : inspect shake_256f_path = some ⟨Spec.shake_256f.sigBytes,0x1000b62c0,false⟩ := by decide
theorem shake_256f_validEdge : execute shake_256f_path Spec.shake_256f.sigBytes = some (.continued 0x1000b62c0) :=
  acceptedEdge shake_256f_checked (by decide)
def shake_256f_trace (msg sig pk : Spec.Bytes) (value : Bool)
    (actual : execute shake_256f_path sig.length = some (.returned value)) :
    LinkedArm.Signer.VerifyTrace Spec.shake_256f msg sig pk value :=
  toVerifyTrace shake_256f_checked msg sig pk value actual
def shake_256f_malformed (msg sig pk : Spec.Bytes) (fits : sig.length < 2^64)
    (bad : sig.length ≠ Spec.shake_256f.sigBytes) :
    LinkedArm.Signer.VerifyTrace Spec.shake_256f msg sig pk false :=
  shake_256f_trace msg sig pk false (rejects shake_256f_checked sig fits bad)

def shake_256f_toHash : List (Nat × Nat) := [(0x1000b62c0,0xf1007cdf), (0x1000b62c4,0x54000f09), (0x1000b62c8,0xf100fcdf), (0x1000b62cc,0x54000f89), (0x1000b62d0,0xf1007eff), (0x1000b62d4,0x54001009), (0x1000b62d8,0xaa0503f4), (0x1000b62dc,0xaa0303fc), (0x1000b62e0,0xaa0203e5), (0x1000b62e4,0xaa0103e4), (0x1000b62e8,0xaa0003f5), (0x1000b62ec,0x910063e8), (0x1000b62f0,0x91008283), (0x1000b62f4,0xaa1c03e1), (0x1000b62f8,0xaa1403e2), (0x1000b62fc,0x94000669)]
theorem shake_256f_hashCall : hashCall shake_256f_path Spec.shake_256f.n Spec.shake_256f.sigBytes
    0x1000b7ca0 shake_256f_toHash = some (expectedCall Spec.shake_256f.n) := by decide
theorem shake_256f_digestPremise {call}
    (actual : hashCall shake_256f_path Spec.shake_256f.n Spec.shake_256f.sigBytes 0x1000b7ca0 shake_256f_toHash = some call)
    (msg sig pk digest : Spec.Bytes) (sigSize : Spec.shake_256f.n ≤ sig.length)
    (pkSize : 2 * Spec.shake_256f.n ≤ pk.length)
    (target : let v := Spec.ArmKeygen.interpret (hashSources Spec.shake_256f sig pk)
      digest = Spec.Hmsg Spec.shake_256f (Spec.ArmKeygen.bytes v call.randomizer)
        (Spec.ArmKeygen.bytes v call.publicSeed) (Spec.ArmKeygen.bytes v call.publicRoot) msg) :
    digest = Spec.Hmsg Spec.shake_256f (sig.take Spec.shake_256f.n)
      (Spec.block Spec.shake_256f pk 0) (Spec.block Spec.shake_256f pk 1) msg :=
  digestPremise shake_256f_hashCall actual msg sig pk digest sigSize pkSize (by decide) (by decide) target

end LinkedAppleVerifyLength
