import HarnessX86.EStore
import HarnessX86.PLoop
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

def saveMem (c : Code) (z : Batch) (s : State) :=
  let m := spill s (z.sp+c.acc) pushes
  if c.n=16 then m.writeLE (z.sp+96) 8 z.last else m

def initMem16 (z : Batch) (s : State) (v : List Word) :=
  let m := saveMem b16 z s
  let m := m.writeLE (z.sp+28) 4 v[4]!.toNat
  let m := m.writeLE (z.sp+24) 4 v[5]!.toNat
  let m := m.writeLE (z.sp+20) 4 v[6]!.toNat
  let m := m.writeLE (z.sp+16) 4 v[7]!.toNat
  let m := m.writeLE (z.sp+88) 8 z.first
  let m := m.writeLE (z.sp+72) 8 z.total
  let m := m.writeLE (z.sp+80) 8 z.blocks
  let m := m.writeLE (z.sp+44) 4 v[0]!.toNat
  let m := m.writeLE (z.sp+40) 4 v[1]!.toNat
  let m := m.writeLE (z.sp+36) 4 v[2]!.toNat
  let m := m.writeLE (z.sp+32) 4 v[3]!.toNat
  m

def initMem24 (z : Batch) (s : State) (v : List Word) :=
  let m := saveMem b24 z s
  let m := m.writeLE (z.sp+24) 4 v[0]!.toNat
  let m := m.writeLE (z.sp+20) 4 v[1]!.toNat
  let m := m.writeLE (z.sp+16) 4 v[2]!.toNat
  let m := m.writeLE (z.sp+12) 4 v[3]!.toNat
  let m := m.writeLE (z.sp+8) 4 v[4]!.toNat
  let m := m.writeLE (z.sp+4) 4 v[5]!.toNat
  let m := m.writeLE (z.sp+32) 4 v[6]!.toNat
  let m := m.writeLE (z.sp+28) 4 v[7]!.toNat
  let m := m.writeLE (z.sp+72) 8 z.last
  let m := m.writeLE (z.sp+64) 8 z.first
  let m := m.writeLE (z.sp+56) 8 z.total
  let m := m.writeLE (z.sp+48) 8 z.blocks
  m

def initMem32 (z : Batch) (s : State) (v : List Word) :=
  let m := saveMem b32 z s
  let m := m.writeLE (z.sp+44) 4 v[0]!.toNat
  let m := m.writeLE (z.sp+40) 4 v[1]!.toNat
  let m := m.writeLE (z.sp+36) 4 v[2]!.toNat
  let m := m.writeLE (z.sp+32) 4 v[3]!.toNat
  let m := m.writeLE (z.sp+28) 4 v[4]!.toNat
  let m := m.writeLE (z.sp+24) 4 v[5]!.toNat
  let m := m.writeLE (z.sp+20) 4 v[6]!.toNat
  let m := m.writeLE (z.sp+16) 4 v[7]!.toNat
  let m := m.writeLE (z.sp+88) 8 z.last
  let m := m.writeLE (z.sp+80) 8 z.first
  let m := m.writeLE (z.sp+72) 8 z.total
  let m := m.writeLE (z.sp+64) 8 z.blocks
  m

def initMem (c : Code) (z : Batch) (s : State) (v : List Word) :=
  if c.n=16 then initMem16 z s v else if c.n=24 then initMem24 z s v else initMem32 z s v

def Enter (c : Code) :=
  ∀ (s : State) (z : Batch) (p n1 n2 : Nat) (v : List Word),
    s.rip=BitVec.ofNat 64 c.entry → s.regs 4=BitVec.ofNat 64 (z.sp+c.acc+48) →
    s.regs 7=BitVec.ofNat 64 p → s.regs 6=BitVec.ofNat 64 z.blocks →
    s.regs 2=BitVec.ofNat 64 z.total → s.regs 1=BitVec.ofNat 64 z.first →
    s.regs 8=BitVec.ofNat 64 n1 → s.regs 9=BitVec.ofNat 64 z.last →
    s.mem.readLE (z.sp+c.frame) 8=n2 →
    z.total≤n1 → z.total≤n2 → n1<2^64 → n2<2^64 → 0<z.total → z.total≤128 →
    z.blocks≤2^47 → z.first≤2^47 → z.last≤2^47 → z.sp+c.frame+8≤2^47 →
    p+32≤2^47 → (z.sp+c.frame≤p ∨ p+32≤z.sp-8) →
    s.mem.accessible z.sp (c.frame+8) true → s.mem.accessible p 32 false →
    Bank s.mem p v → v.length=8 →
    ReachesRet image (BitVec.ofNat 64 c.outer) s fun t =>
      Outer c z t 0 ∧ Warm c t v ∧ t.mem=initMem c z s v

theorem enter16 : Enter b16 := by
  intro s z p n1 n2 v pc h4 h7 h6 h2 h1 h8 h9 last l1 l2 hn1 hn2 pos ht hd hf hl hs hp ne hw hr b hv
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := W32.bank_eight b hv
  simp [Code.frame,Code.acc,Code.target,b16,rd20a7e0,Nat.add_assoc] at pc h4 last hs ne hw ⊢
  janus64_run until [0x20a556]
  all_goals try omega
  all_goals
    refine ⟨?_,?_,?_⟩
    · simp [Outer,setRegF,h6,h1]
      all_goals bv_omega
    · simp [Warm,setRegF]
    · simp only [Seed.trim32]
      rfl

theorem enter24 : Enter b24 := by
  intro s z p n1 n2 v pc h4 h7 h6 h2 h1 h8 h9 last l1 l2 hn1 hn2 pos ht hd hf hl hs hp ne hw hr b hv
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := W32.bank_eight b hv
  simp [Code.frame,Code.acc,Code.target,b24,rd210bc0,Nat.add_assoc] at pc h4 last hs ne hw ⊢
  janus64_run until [0x21097a]
  all_goals try omega
  all_goals
    refine ⟨?_,?_,?_⟩
    · simp [Outer,setRegF,h6,h1,h2,h9]
      all_goals bv_omega
    · simp [Warm,setRegF]
    · simp only [Seed.trim32]
      rfl

theorem enter32 : Enter b32 := by
  intro s z p n1 n2 v pc h4 h7 h6 h2 h1 h8 h9 last l1 l2 hn1 hn2 pos ht hd hf hl hs hp ne hw hr b hv
  obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := W32.bank_eight b hv
  simp [Code.frame,Code.acc,Code.target,b32,rd217350,Nat.add_assoc] at pc h4 last hs ne hw ⊢
  janus64_run until [0x2170f4]
  all_goals try omega
  all_goals
    refine ⟨?_,?_,?_⟩
    · simp [Outer,setRegF,h6,h1,h2,h9]
      all_goals bv_omega
    · simp [Warm,setRegF]
    · simp only [Seed.trim32]
      rfl

end Sha.Portable
end HarnessX86.Process
