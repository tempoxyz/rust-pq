import re,sys
sys.path.insert(0,'/private/tmp/claude-502/-Users-alpharush-dev-rust-pq/69ad0a52-da83-4267-8c6a-f945fc59a857/scratchpad/gen24')
from port import port
D='/Users/alpharush/dev/spike/rust-pq-main/lean-bin/Harness/Shake/'
src=open(D+'Kg16Ok.lean').read()
spec=src[src.index('def kg16Spec'):src.index('theorem m80a')]
spec=port(spec,[('def kg16Spec','def kg16SpecG (q : BitVec 64)'),('0x123001a#64','q'),('0x123002a#64','(q + 16#64)')])
main=src[src.index('set_option maxRecDepth 20000 in'):src.index('/-- `slh_keygen_internal::<16>` meets')]
main=port(main,[
 ('''theorem kg_main (hmc : MemcpyOk)
    (hx : ∀ z, subroutine_ok Harness.Text.textProg 0x22507c#64 (xmss16Spec z)) :
    subroutine_ok Harness.Text.textProg 0x224f80#64 kg16Spec := by''',
  '''theorem kg_main {prog : Program} {base : BitVec 64} (hcode : prog.hasCode base kg16Words)
    (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) 0x100c000#64 + 0x1a#64 = q)
    (hmc : subroutine_ok prog (base + 0xa670#64) stdMemcpySpec)
    (hx : ∀ z, subroutine_ok prog (base + 0xfc#64) (xmss16Spec z)) :
    subroutine_ok prog base (kg16SpecG q) := by'''),
 ('simp only [kg16Spec]','simp only [kg16SpecG]'),
 ('m80a, seed_eq,','m80a, seedG_eq q,'),
 ('← seed_eq]','← seedG_eq q]'),
 ('(kpro_m s0','(kpro_m hcode q hq s0'),
 ('call_xmss16 hp','call_xmss16G hp'),
 ('0x225008#64','(base + 0x88#64)'),
 ('0x123001a#64','q'),('0x123002a#64','(q + 16#64)'),
 ('(kepi s8','(kepi hcode s8'),
])
for i in range(1,7): main=port(main,[(f'(cp{i} hmc',f'(cp{i} hcode hmc')])
assert '0x22' not in main, [l for l in main.split('\n') if '0x22' in l]
xm=open(D+'Xmss16Frame.lean').read()
cx=xm[xm.index('theorem call_xmss16 '):xm.index('theorem call_pair16')]
cx=port(cx,[('theorem call_xmss16 (z : Nat) (h : subroutine_ok Harness.Text.textProg 0x22507c#64 (xmss16Spec z))',
  'theorem call_xmss16G {prog : Program} {xa : BitVec 64} (z : Nat) (h : subroutine_ok prog xa (xmss16Spec z))'),
  ('Harness.Text.textProg','prog'),('(hpc : s.pc = 0x22507c#64)','(hpc : s.pc = xa)')])
lemmas=src[src.index('theorem m80a'):src.index('set_option maxRecDepth 20000 in')]
hdr='''/-
Position-independent pilot: `slh_keygen_internal::<16>` for any program holding `kg16Words` at any
`base`, with `xmss_node::<16>` at `base + 0xfc` and `memcpy` at `base + 0xa670` (the `bl`
immediates) and the globals at `q` / `q + 16`, `q` being what the `adrp`/`add` pair at `base + 0x10`
computes. `kg16_ok'` re-derives `Kg16.kg16_ok` from it at `base = 0x224f80`.
-/
import Harness.Shake.Kg16PiFrame
import Harness.Shake.Kg16Ok
open Arm64 ProofLib ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs
  Harness.MemOps Harness.Shake.Xmss16 Harness.Shake.Start16 Harness.Shake.Kg16

namespace Harness.Shake.Kg16Pi

arm64_proof_prelude

/-- `Kg16.kg16Spec` with `SK.prf` at `q` and `PK.seed` at `q + 16`. -/
'''
lemmas_note='-- `m80a`, `m80b`, `m64`, `m32`, `cat4`, `cat2`, `saved_mem` are `Kg16`\'s (address-free).\n\n'
tail='''
/-- At `q = 0x123001a` the generic spec is `Kg16.kg16Spec`. -/
theorem kg16SpecG_eq : kg16SpecG 0x123001a#64 = kg16Spec := rfl

/-- `Kg16.kg16_ok`, as the instance of `kg_main` at `0x224f80`. -/
theorem kg16_ok' : Kg16Ok := fun hms hmc =>
  kg16SpecG_eq ▸ kg_main kg16_hasCode 0x123001a#64 (by decide) hmc (xmss16_ok hms hmc)

end Harness.Shake.Kg16Pi
'''
open(D+'Kg16PiOk.lean','w').write(hdr+spec+cx+lemmas_note+main+tail)
