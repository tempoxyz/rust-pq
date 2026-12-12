/-
Machine interface between the public signing wrapper and the internal
SHAKE-128s/f implementation in the harness. In particular, parameter
storage is read-only, and write_all can spill into the returned frame.
-/
import Harness.Shake.Sign16Spec
import Harness.Shake.Sign16Blk3
import Harness.Shake.Params16
import Harness.Shake.HMsg16Ok
open Arm64 ProofLib Harness.Sponge.Finish Harness.Adrs

namespace Harness.Shake.Sign16

/-- The returned `Vec<u8>`: not the failure niche, a nonempty, writable-to-stdout
range, and the spill slot that the caller's next `write_all` can reuse. -/
abbrev OutSig (outp sp : BitVec 64) (sig : List (BitVec 8)) : SepProp :=
  ∃∗ cap : BitVec 64, ∃∗ ptr : BitVec 64, ∃∗ tmp : BitVec 64, ∃∗ Rest : SepProp,
    ⌜cap.toNat < 2 ^ 63 ∧ 0 < sig.length ∧ sig.length < 65536 ∧
      ptr.toNat + sig.length ≤ Arm64.USER_VA_LIMIT⌝ ∗
    ((sp - 16#64) ↦₆₄ tmp) ∗ (outp ↦₆₄ cap) ∗ ((outp + 8#64) ↦₆₄ ptr) ∗
    ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ (ptr ↦ₛ sig) ∗ Rest

/-- The heap the signer's per-layer work may use. -/
abbrev sgW (p : _root_.Spec.Params) : Nat :=
  2500 + 6 * (560 + 16 * p.hp) + 2 * (p.d * (560 + 16 * p.hp))

/-- `slh_sign_internal_with::<Shake, 16>`: `x0` the return slot, `x1` the parameters, `x2, x3`
the message; the secret key at `0x1244642`, `addrnd` at `0x1244682`. -/
def sign16Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, outp, P, pm, msg, sk, addrnd, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = outp ∧ s0.readReg64 (.gpr 1#5) = P ∧
      s0.readReg64 (.gpr 2#5) = pm ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length ∧
      p.family = .shake ∧ p.n = 16 ∧ p.Valid ∧ sk.length = 64 ∧ addrnd.length = 16 ∧
      msg.length < 2 ^ 64 ∧
      off + p.m + 48 * p.k + 200 + 7 * (p.k * (16 + 16 * p.a)) + p.d * sgW p +
        p.d * (560 + 16 * p.hp) ≤ 0x1000000⌝ ∗
    Vfy16.PrmR P 16 p.m p.h p.d p.hp p.a p.k ∗ (pm ↦ₛ msg) ∗ (0x1244642#64 ↦ₛ sk) ∗
    (0x1244682#64 ↦ₛ addrnd) ∗ memRegion outp 24 ∗
    Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ TypS ∗ rc ∗ HMsg16.HeapAt off ∗
    stackFrameAt s0.sp 10768
  post := fun (p, outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (Sig16.signB p msg sk addrnd)

/-- sign16Spec at a fixed parameter set p, with FIPS 205's slh_sign_internal as the returned
signature. -/
def sign16SpecAt (p : _root_.Spec.Params) : Arm64.Spec (BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (outp, P, pm, msg, sk, addrnd, off) s0 =>
    sign16Spec.pre (p, outp, P, pm, msg, sk, addrnd, off) s0
  post := fun (outp, _P, _pm, msg, sk, addrnd, _off) s0 _sf =>
    OutSig outp s0.sp (_root_.Spec.slhSignInternal p msg sk addrnd)

end Harness.Shake.Sign16
