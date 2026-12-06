import re,sys
sys.path.insert(0,'/private/tmp/claude-502/-Users-alpharush-dev-rust-pq/69ad0a52-da83-4267-8c6a-f945fc59a857/scratchpad/gen24')
from port import port
D='/Users/alpharush/dev/spike/rust-pq-main/lean-bin/Harness/Shake/'
src=open(D+'Kg16Frame.lean').read().split('\n')
body='\n'.join(src[64:])   # from kpro's set_option on
BASE=0x224f80
def pcoff(m):
    v=int(m.group(1),16)
    return f'(base + {hex(v-BASE)}#64)' if v!=BASE else 'base'
body=port(body,[
 ('Harness.Text.textProg','prog'),
 ('  have hcode := kg16_hasCode\n',''),
 ('(hmc : MemcpyOk)','(hmc : subroutine_ok prog (base + 0xa670#64) stdMemcpySpec)'),
 ('call_memcpy hmc','call_memcpyG hmc'),
 ('Seed16 h0','SeedG q h0'),
 ('0x123002a#64','(q + 16#64)'),
 ('0x123001a#64','q'),
 ('theorem kpro (s : State)','theorem kpro (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) 0x100c000#64 + 0x1a#64 = q) (s : State)'),
 ('theorem kpro_m (s : State)','theorem kpro_m (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) 0x100c000#64 + 0x1a#64 = q) (s : State)'),
 ('exact kpro s h0','exact kpro hcode q hq s h0'),
])
body=re.sub(r'\b0x(22[45][0-9a-f]{3})#64',pcoff,body)
body=body.replace('end Harness.Shake.Kg16','end Harness.Shake.Kg16Pi')
# drop saved80 (reused)
i=body.index('theorem saved80'); j=body.index('/-- The epilogue')
body=body[:i]+body[j:]
hdr='''/-
Position-independent pilot: `slh_keygen_internal::<16>`'s blocks (`Kg16Frame`) restated for any
program holding `kg16Words` at any `base`. Branch targets are `base + offset`; the globals are a
parameter `q` (`SK.prf`; `PK.seed` is `q + 16`) tied to `base` by the `adrp`/`add` pair at
`base + 0x10`. The address-free pieces (`Saved6`, `lo4`, `gather_hw`, `saved80`, `keep_cs`) are
`Kg16Frame`'s.
-/
import Harness.Shake.Kg16Frame
open Arm64 ProofLib ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16
  Harness.Shake.Start16 Harness.Shake.Kg16

namespace Harness.Shake.Kg16Pi

arm64_proof_prelude

/-- What `adrp xd, #off` at `pc` computes: `pc`'s 4 KiB page plus `off`. -/
def adrpTarget (pc off : BitVec 64) : BitVec 64 := (pc &&& ~~~0xfff#64) + off

/-- `PK.seed` at `q + 16`, as the prologue reads it: eight halfwords. -/
def SeedG (q : BitVec 64) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) : SepProp :=
  ((q + 16#64) ↦₁₆ h0) ∗ ((q + 18#64) ↦₁₆ h1) ∗ ((q + 20#64) ↦₁₆ h2) ∗ ((q + 22#64) ↦₁₆ h3) ∗
  ((q + 24#64) ↦₁₆ h4) ∗ ((q + 26#64) ↦₁₆ h5) ∗ ((q + 28#64) ↦₁₆ h6) ∗ ((q + 30#64) ↦₁₆ h7)

theorem seedG_eq (q : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      SeedG q (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12)
        (b15 ++ b14) := by
  simp only [SeedG, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- `call_memcpy` for `memcpy` at any address of any program. -/
theorem call_memcpyG {prog : Program} {mc : BitVec 64} (hmc : subroutine_ok prog mc stdMemcpySpec)
    (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = mc) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst bs.length ∗ (src ↦ₛ bs) ∗ F) post := by
  refine SepWP.call_subroutine_frame hmc (x := (dst, src, bs)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [stdMemcpySpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [stdMemcpySpec, sepConj_assoc]
    exact SepWP.pure_elim fun ⟨hx0', _⟩ => hnext sf hpc' hrun' hal' hsp' hcs hx0'

section
variable {prog : Program} {base : BitVec 64} (hcode : prog.hasCode base kg16Words)
include hcode

'''
body=body.replace('end Harness.Shake.Kg16Pi','end\n\nend Harness.Shake.Kg16Pi')
open(D+'Kg16PiFrame.lean','w').write(hdr+body)
