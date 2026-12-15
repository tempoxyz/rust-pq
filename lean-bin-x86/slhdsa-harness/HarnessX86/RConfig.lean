/- XMSS recovery: the SHAKE variants inline the WOTS+ verification chain.
The register allocation, scratch locations and the two authentication-path
orders are all determined by the linked entry point. -/
import HarnessX86.Hashes
import HarnessX86.RFeed16
import HarnessX86.RFeed24
import HarnessX86.RFeed32
import HarnessX86.DigitsSpec
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery

structure R where
  tree : Hash
  dig : Digits.D
  n : Nat
  pc : Nat
  aa : Nat
  bb : Nat
  x : Nat
  tmp : Nat
  acc : Nat
  ar : Nat
  br : Nat
  seedR : Nat
  jr : Nat
  be : Nat
  treeBE : Nat
  kp : Nat
  ht : Nat
  len : Nat
  d : Nat
  dlen : Nat
  dp : Nat
  safe : Nat
  idx : Nat
  seeded : Nat
  digit : Nat
  head : Nat
  jump : Nat
  body : Nat
  copy1 : Nat
  copy2 : Nat
  pad : Nat
  perm : Nat
  update : Nat
  done : Nat
  last : Nat
  lastCopy : Nat
  lastPad : Nat
  lastPerm : Nat
  path : Nat
  climb : Nat
  after : Nat
  finish : Nat
  ret : Nat
  one : ByteLoop
  two : ByteLoop
  three : ByteLoop
  fold : ByteLoop
  cross : Nat

abbrev v16 : R :=
  ⟨tree16,Digits.d16,16,0x21bb40,96,328,0,0,536,12,13,15,3,28,
   88,16,24,40,48,56,64,72,80,
   0x21bbc2,0x21bb8b,0x21bc43,0x21bc99,0x21bcb0,0x21be61,0x21bef1,0x21bef1,0x21bf37,
   0x21bf37,0x21bf4b,0x21bfd7,0x21bfef,0x21bff6,0x21c03e,0x21c0cc,0x21c132,
   0x21c11b,0x21c195,0x21c1da,
   r16_1,r16_2,r16_3,r16_4,0x21bfc7⟩

abbrev v24 : R :=
  ⟨tree24,Digits.d24,24,0x21f2a0,144,376,80,16,584,13,3,12,15,60,
   136,8,56,72,104,120,128,112,48,
   0x21f336,0x21f2ed,0x21f3d3,0x21f434,0x21f461,0x21f631,0x21f6c1,0x21f6d2,0x21f71b,
   0x21f440,0x21f780,0x21f81b,0x21f836,0x21f847,0x21f898,0x21f8ef,0x21f962,
   0x21f93b,0x21f9dd,0x21f9f3,
   r24_1,r24_2,r24_3,r24_4,0x21f80b⟩

abbrev v32 : R :=
  ⟨tree32,Digits.d32,32,0x222b60,128,392,336,16,600,3,12,15,13,60,
   120,8,56,72,80,96,104,88,112,
   0x222bf4,0x222bab,0x222c78,0x222ce0,0x222d17,0x222ee1,0x222f71,0x222f7e,0x222fc7,
   0x222cf0,0x223020,0x2230cb,0x2230e6,0x2230f3,0x223144,0x22319f,0x223212,
   0x2231ed,0x223286,0x22329c,
   r32_1,r32_2,r32_3,r32_4,0x2230bb⟩

abbrev R.frame (r : R) : Nat := r.acc+264
def R.count (r : R) := 2*r.n+3
def R.sigLen (r : R) (hp : Nat) := (r.count+hp)*r.n

structure Args where
  sp : Nat
  d : Nat
  seed : Nat
  sig : Nat
  hp : Nat
  kp : Nat
  layer : Nat
  tree : Nat

def Args.address (z : Args) : Spec.Adrs := ⟨z.layer,z.tree,0,z.kp,0,0⟩

structure Layout (r : R) : Prop where
  positive : 0 < r.n
  size : r.n ≤ 32
  n : r.dig.n = r.n
  width : r.tree.n = r.n
  bound : r.frame ≤ 896
  align : r.frame%16 = 0
  room : 96 ≤ r.aa
  between : r.aa+208 ≤ r.bb
  above : r.bb+208 = r.acc
  tmp : r.tmp+r.n ≤ r.aa
  xa : r.x+r.n ≤ r.aa ∨ r.aa+208 ≤ r.x
  xb : r.x+r.n ≤ r.bb
  free : r.aa+32 ≤ r.bb-24
  seeded : r.seeded < 2^47
  digit : r.digit < 2^47
  copy1 : r.copy1 < 2^47
  copy2 : r.copy2 < 2^47
  result : r.perm < 2^47
  low : 0x21a3c0+1382 ≤ r.perm
  last : r.lastCopy < 2^47
  finalPc : r.lastPerm < 2^47
  lowFinal : 0x21a3c0+1382 ≤ r.lastPerm
  after : r.after < 2^47

theorem layout16 : Layout v16 := by constructor <;> decide
theorem layout24 : Layout v24 := by constructor <;> decide
theorem layout32 : Layout v32 := by constructor <;> decide

end Recovery
end HarnessX86.Process
