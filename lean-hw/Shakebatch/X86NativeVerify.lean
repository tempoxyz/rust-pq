import Slhdsa.Proofs.ShakeXmss
import Shakebatch.X86Stream
import Shakebatch.X86Feature
import Shakebatch.NativeApi
import Cachepath.NativeVerify.ForsRecovery
import Cachepath.NativeVerify.WotsDispatch

open Aeneas Aeneas.Std Result

namespace slhdsa.ShakeBatch.X86Native
noncomputable section

open slhdsa.Shake

abbrev x86Active : slhdsa.NativeVerify.Active Kxdispatch.machine :=
  slhdsa.NativeVerify.fullActive Kxdispatch.machine KxdispatchRust.shake256.parallel.available

@[instance_reducible]
def forsKernel : slhdsa.NativeVerify.Fors.ActiveKernel Kxdispatch.machine where
  run := x86Active

@[instance_reducible]
def wotsKernel : slhdsa.NativeVerify.Wots.Dispatch Kxdispatch.machine where
  permute := x86Active

def wots {N : Usize} (sig : Slice U8) (m seed : Array U8 N) (a : slhdsa.address.Adrs) :
    Result (Array U8 N) :=
  @slhdsa.NativeVerify.Wots.dispatch Kxdispatch.machine wotsKernel
    slhdsa.ShakeBatch.scalarStream slhdsa.ShakeBatch.X86.available N sig m seed a

theorem wots_spec {N : Usize} (p : slhdsa.params.Params) (hp : PN p N) (sig : Slice U8)
    (m seed : Array U8 N) (a : slhdsa.address.Adrs)
    (enough : N.val * (2 * N.val + 3) ≤ sig.length)
    (domain : a.typ = slhdsa.address.WOTS_HASH ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    wots sig m seed a ⦃ out => bytes out.val = Spec.wotsPkFromSig (Shake.params p)
      (bytes sig.val) (bytes m.val) (bytes seed.val) (adrsS a) ⦄ :=
  @slhdsa.NativeVerify.Wots.dispatch_spec Kxdispatch.machine wotsKernel
    slhdsa.ShakeBatch.scalarStream slhdsa.ShakeBatch.scalarStreamCorrect
    slhdsa.ShakeBatch.X86.available N p hp sig m seed a enough domain
    GatherRust.avx512Available (slhdsa.ShakeBatch.X86.available_spec p hp)
    slhdsa.NativeVerify.x86 (fun _ => by decide)

def fors {N : Usize} (p : slhdsa.params.Params) (sig md : Slice U8) (seed : Array U8 N)
    (a : slhdsa.address.Adrs) : Result (Array U8 N) :=
  @slhdsa.NativeVerify.Fors.dispatched Kxdispatch.machine forsKernel
    slhdsa.ShakeBatch.scalarStream slhdsa.ShakeBatch.X86.available N p sig md seed a

theorem fors_spec {N : Usize} (p : slhdsa.params.Params) (hp : PN p N) (sig md : Slice U8)
    (seed : Array U8 N) (a : slhdsa.address.Adrs)
    (len : sig.length = p.k.val * (1 + p.a.val) * N.val)
    (mdLen : md.length = (p.k.val * p.a.val + 7) / 8)
    (domain : a.typ = slhdsa.address.FORS_TREE ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    fors p sig md seed a ⦃ out => bytes out.val = Spec.forsPkFromSig (Shake.params p)
      (bytes sig.val) (bytes md.val) (bytes seed.val) (adrsS a) ⦄ :=
  @slhdsa.NativeVerify.Fors.dispatched_fips Kxdispatch.machine forsKernel
    slhdsa.ShakeBatch.scalarStream slhdsa.ShakeBatch.scalarStreamCorrect
    N slhdsa.ShakeBatch.X86.available p hp sig md seed a domain len mdLen
    GatherRust.avx512Available (slhdsa.ShakeBatch.X86.available_spec p hp)
    slhdsa.NativeVerify.x86 (fun _ => by decide)

def xmssPk {N : Usize} (p : slhdsa.params.Params) (idx : U32) (sig : Slice U8)
    (m seed : Array U8 N) (a : slhdsa.address.Adrs) : Result (Array U8 N) := do
  let a1 ← slhdsa.address.Adrs.with_type a slhdsa.address.WOTS_HASH
  let a2 ← slhdsa.address.Adrs.with_keypair a1 idx
  let node ← wots sig m seed a2
  let n ← 2#usize * N
  let len ← n + slhdsa.params.LEN2
  let a3 ← slhdsa.address.Adrs.with_type a slhdsa.address.TREE
  slhdsa.shake.xmss.climb node idx sig len p.hp seed a3

theorem xmssSpec {N : Usize} (p : slhdsa.params.Params) (hp : PN p N) (idx : U32)
    (sig : Slice U8) (m : Array U8 N) (seed : Array U8 N) (a : slhdsa.address.Adrs)
    (h : sig.length = (2 * N.val + 3 + p.hp.val) * N.val) (hidx : idx.val < 2 ^ p.hp.val) :
    xmssPk p idx sig m seed a ⦃ r =>
      bytes r.val = Spec.xmssPkFromSig (Shake.params p) idx.val (bytes sig.val) (bytes m.val)
        (bytes seed.val) (adrsS a) ⦄ := by
  unfold xmssPk
  have hhp := valid_hp_le p hp.valid
  have hN32 := hp.le32
  simp only [LEN2_eq]
  let* ⟨ a1, a1_post, a1_post1 ⟩ ← slhdsa.with_type_spec
  let* ⟨ a2, a2_post ⟩ ← with_keypair_spec
  have hsl : N.val * (2 * N.val + 3) ≤ sig.length := by
    rw [h]; have := Nat.mul_le_mul_right N.val (show 2 * N.val + 3 ≤ 2 * N.val + 3 + p.hp.val by omega)
    rw [Nat.mul_comm] at this; exact this
  let* ⟨ node, node_post ⟩ ← wots_spec p hp sig m seed a2 hsl (by simp [a2_post, a1_post1])
  let* ⟨ i, i_post ⟩ ← Usize.mul_spec
  let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
  let* ⟨ a3, a3_post, a3_post1 ⟩ ← slhdsa.with_type_spec
  apply WP.spec_mono
  · exact slhdsa.Shake.climb_spec p hp node idx sig i1 p.hp seed a3 0 idx.val
      (by rw [i1_post, i_post, h]) (by omega) (by simp) hidx
  · intro r hr
    rw [hr, node_post, a3_post, i1_post, i_post]
    simp only [Spec.xmssPkFromSig]
    rw [wotsPkFromSig_take, show (Shake.params p).len = _ from hp.len,
      show (Shake.params p).n = _ from hp.n, show (Shake.params p).hp = _ from paramsS_hp p]
    simp [a2_post, a1_post1, adrsS,
      Spec.Adrs.setTypeAndClear, Spec.WOTS_HASH, slhdsa.address.WOTS_HASH, Spec.TREE, slhdsa.address.TREE]

def spongeBindings : List (Lean.Name × Lean.Name) :=
  PlatformProof.spongeBindings `slhdsa.ShakeBatch.X86 `KxouterRust ++
    [(`slhdsa.shake256.Sponge.mk, `KxouterRust.shake256.Sponge.mk),
     (`shake256.Sponge, `KxouterRust.shake256.Sponge)]

end
end slhdsa.ShakeBatch.X86Native
