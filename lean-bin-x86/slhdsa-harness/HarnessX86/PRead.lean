import HarnessX86.PPick
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem load22 (m : Memory) (a : Nat) :
    BitVec.ofNat 64 (m.readLE (a+20) 4) >>> 16 = BitVec.ofNat 64 (m.readLE (a+22) 2) := by
  have h : m.readLE (a+20) 4 < 2^32 := readLE_lt _ _ _
  have e : m.readLE (a+20) 4/65536 = m.readLE (a+22) 2 := get_high _ _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  omega

theorem slotPtr (a i : Nat) :
    BitVec.ofNat 64 a + (BitVec.ofNat 64 i <<< 6) = BitVec.ofNat 64 (a+64*i) := by
  rw [BitVec.ofNat_add,Nat.mul_comm]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]

theorem read16 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x20a556#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (h6 : s.regs 6=BitVec.ofNat 64 z.blocks) (h1 : s.regs 1=BitVec.ofNat 64 z.first)
    (ix : s.regs 8=BitVec.ofNat 64 j)
    (rp : s.mem.readLE (z.sp+96) 8=z.last)
    (hj : j<z.total) (hn : z.total≤128)
    (hs : z.sp+664≤2^47) (hd : z.blocks+64*z.total≤2^47)
    (hf : z.first+4*z.total≤2^47) (hl : z.last+4*z.total≤2^47)
    (nd : z.sp+664≤z.blocks ∨ z.blocks+64*z.total≤z.sp-8)
    (nf : z.sp+664≤z.first ∨ z.first+4*z.total≤z.sp-8)
    (nl : z.sp+664≤z.last ∨ z.last+4*z.total≤z.sp-8)
    (hw : s.mem.accessible z.sp 664 true) (wd : s.mem.accessible z.blocks (64*z.total) true)
    (rf : s.mem.accessible z.first (4*z.total) false) (rl : s.mem.accessible z.last (4*z.total) false)
    (e : s.mem.readLE (z.first+4*j) 4=start) (g : s.mem.readLE (z.last+4*j) 4=stop)
    (hs' : start<2^32) (he' : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if start<stop then 0x20a5b6 else 0x20a510)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧
      t.regs 6=BitVec.ofNat 64 z.blocks ∧
      t.regs 8=BitVec.ofNat 64 j ∧
      t.regs 7=BitVec.ofNat 64 (z.atBlock j) ∧
      t.regs 9=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      t.regs 3=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+24) 4) ∧
      t.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+28) 4) ∧
      t.regs 10=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+32) 4) ∧
      t.regs 5=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+36) 4) ∧
      stable [12,13,14,15] s t ∧ t.mem=pickMem b16 s.mem z j start stop := by
  rw [Nat.mul_comm 4 j] at e g
  janus64_run until [0x20a5b6,0x20a510]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    simp [setRegF,stable,Batch.atBlock,Nat.mul_comm j 64,h4,h6,small4,
      Seed.cast4,load22,slotPtr,pickMem,b16,Nat.mod_eq_of_lt hs',Nat.mod_eq_of_lt he']


theorem read24 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x21097a#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (h6 : s.regs 6=BitVec.ofNat 64 z.blocks) (h1 : s.regs 1=BitVec.ofNat 64 z.first)
    (ix : s.regs 14=BitVec.ofNat 64 j)
    (h2 : s.regs 2=BitVec.ofNat 64 z.total) (h9 : s.regs 9=BitVec.ofNat 64 z.last)
    (hj : j<z.total) (hn : z.total≤128)
    (hs : z.sp+648≤2^47) (hd : z.blocks+64*z.total≤2^47)
    (hf : z.first+4*z.total≤2^47) (hl : z.last+4*z.total≤2^47)
    (_nd : z.sp+648≤z.blocks ∨ z.blocks+64*z.total≤z.sp-8)
    (_nf : z.sp+648≤z.first ∨ z.first+4*z.total≤z.sp-8)
    (_nl : z.sp+648≤z.last ∨ z.last+4*z.total≤z.sp-8)
    (hw : s.mem.accessible z.sp 648 true) (wd : s.mem.accessible z.blocks (64*z.total) true)
    (rf : s.mem.accessible z.first (4*z.total) false) (rl : s.mem.accessible z.last (4*z.total) false)
    (e : s.mem.readLE (z.first+4*j) 4=start) (g : s.mem.readLE (z.last+4*j) 4=stop)
    (hs' : start<2^32) (he' : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if start<stop then 0x2109b3 else 0x210920)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧
      t.regs 6=BitVec.ofNat 64 z.blocks ∧
      t.regs 14=BitVec.ofNat 64 j ∧
      t.regs 1=BitVec.ofNat 64 z.first ∧
      t.regs 2=BitVec.ofNat 64 z.total ∧
      t.regs 9=BitVec.ofNat 64 z.last ∧
      t.regs 8=BitVec.ofNat 64 (z.atBlock j) ∧
      t.regs 12=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+16) 4) ∧
      t.regs 10=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      t.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+40) 4) ∧
      t.regs 15=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+44) 4) ∧
      t.regs 13=BitVec.ofNat 64 start ∧
      t.mem=pickMem b24 s.mem z j start stop := by
  rw [Nat.mul_comm 4 j] at e g
  janus64_run until [0x2109b3,0x210920]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    simp [setRegF,Batch.atBlock,Nat.mul_comm j 64,h4,h6,ix,h1,h2,h9,
      Seed.cast4,load22,slotPtr,pickMem,b24,bv64 start start (Nat.mod_eq_of_lt hs'),Nat.mod_eq_of_lt he']


theorem read32 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x2170f4#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (h6 : s.regs 6=BitVec.ofNat 64 z.blocks) (h1 : s.regs 1=BitVec.ofNat 64 z.first)
    (ix : s.regs 8=BitVec.ofNat 64 j)
    (h2 : s.regs 2=BitVec.ofNat 64 z.total) (h9 : s.regs 9=BitVec.ofNat 64 z.last)
    (hj : j<z.total) (hn : z.total≤128)
    (hs : z.sp+648≤2^47) (hd : z.blocks+64*z.total≤2^47)
    (hf : z.first+4*z.total≤2^47) (hl : z.last+4*z.total≤2^47)
    (_nd : z.sp+648≤z.blocks ∨ z.blocks+64*z.total≤z.sp-8)
    (_nf : z.sp+648≤z.first ∨ z.first+4*z.total≤z.sp-8)
    (_nl : z.sp+648≤z.last ∨ z.last+4*z.total≤z.sp-8)
    (hw : s.mem.accessible z.sp 648 true) (wd : s.mem.accessible z.blocks (64*z.total) true)
    (rf : s.mem.accessible z.first (4*z.total) false) (rl : s.mem.accessible z.last (4*z.total) false)
    (e : s.mem.readLE (z.first+4*j) 4=start) (g : s.mem.readLE (z.last+4*j) 4=stop)
    (hs' : start<2^32) (he' : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if start<stop then 0x21713b else 0x217080)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧
      t.regs 6=BitVec.ofNat 64 z.blocks ∧
      t.regs 8=BitVec.ofNat 64 j ∧
      t.regs 1=BitVec.ofNat 64 z.first ∧
      t.regs 2=BitVec.ofNat 64 z.total ∧
      t.regs 9=BitVec.ofNat 64 z.last ∧
      t.regs 10=BitVec.ofNat 64 (z.atBlock j) ∧
      t.regs 5=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+16) 4) ∧
      t.regs 11=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+20) 4) ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      t.regs 15=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+40) 4) ∧
      t.regs 3=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+44) 4) ∧
      t.regs 12=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+48) 4) ∧
      t.regs 13=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+52) 4) ∧
      t.regs 14=BitVec.ofNat 64 start ∧
      t.mem=pickMem b32 s.mem z j start stop := by
  rw [Nat.mul_comm 4 j] at e g
  janus64_run until [0x21713b,0x217080]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    simp [setRegF,Batch.atBlock,Nat.mul_comm j 64,h4,h6,ix,h1,h2,h9,
      Seed.cast4,load22,slotPtr,pickMem,b32,bv64 start start (Nat.mod_eq_of_lt hs'),Nat.mod_eq_of_lt he']

end Sha.Portable
end HarnessX86.Process
