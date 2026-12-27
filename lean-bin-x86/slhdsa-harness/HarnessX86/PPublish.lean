import HarnessX86.PHash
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

theorem add_BE (x y : Word) :
    revBytesNat 4 ((x.toNat%4294967296+y.toNat%4294967296)%4294967296) =
      revBytesNat 4 (y+x).toNat := by
  rw [BitVec.add_comm y,BitVec.toNat_add,Nat.mod_add_mod,Nat.add_mod_mod]

theorem reg_BE (u : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (revBytesNat 4 u))=BitVec.ofNat 64 (revBytesNat 4 u) := by
  have : revBytesNat 4 u<2^32 := rev_bound 4 u
  bv_omega

theorem publish16 (s : State) (sp : Nat) (v : List Word) (z : W32.Vector)
    (pc : s.rip=0x20a871#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hi : sp+160≤2^47) (hw : s.mem.accessible sp 160 true)
    (key : Keys b16 s.mem sp v)
    (g : mirrors rd20a7e0 s) (r : W32.inRegs rd20a7e0 s z) :
    ReachesRet image 0x20a8b7 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable rd20a7e0.live s t ∧ Warm b16 t v ∧
      t.regs 0=BitVec.ofNat 64 (wordBE (W32.feed v z) 0) ∧
      t.regs 7=BitVec.ofNat 64 (wordBE (W32.feed v z) 3) ∧
      t.mem=emit s.mem (sp+144) (W32.feed v z) 4 := by
  rcases z with ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩
  simp only [W32.inRegs,rd20a7e0] at r
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7⟩ := r
  have m10 := (g 10 15 (by decide)).trans r1
  have k0 : s.mem.readLE (sp+44) 4=v[0]!.toNat := key 0 (by decide)
  have k1 : s.mem.readLE (sp+40) 4=v[1]!.toNat := key 1 (by decide)
  have k2 : s.mem.readLE (sp+36) 4=v[2]!.toNat := key 2 (by decide)
  have k3 : s.mem.readLE (sp+32) 4=v[3]!.toNat := key 3 (by decide)
  janus64_run until [0x20a8b7]
  refine ⟨by simp [stable,rd20a7e0,setRegF],?_⟩
  refine ⟨?_,?_⟩
  · intro _
    simp [setRegF]
  simp only [reverse4,add_BE,reg_BE]
  exact ⟨rfl,rfl,rfl⟩


theorem publish24 (s : State) (sp : Nat) (v : List Word) (z : W32.Vector)
    (pc : s.rip=0x210c50#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hi : sp+152≤2^47) (hw : s.mem.accessible sp 152 true)
    (key : Keys b24 s.mem sp v)
    (g : mirrors rd210bc0 s) (r : W32.inRegs rd210bc0 s z) :
    ReachesRet image 0x210ca1 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable rd210bc0.live s t ∧ t.regs 0=BitVec.ofNat 64 (wordBE (W32.feed v z) 0) ∧
      t.regs 3=BitVec.ofNat 64 (wordBE (W32.feed v z) 5) ∧
      t.mem=emit s.mem (sp+128) (W32.feed v z) 6 := by
  rcases z with ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩
  simp only [W32.inRegs,rd210bc0] at r
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7⟩ := r
  have m3 := (g 3 2 (by decide)).trans r5
  have m14 := (g 14 8 (by decide)).trans r1
  have k0 : s.mem.readLE (sp+24) 4=v[0]!.toNat := key 0 (by decide)
  have k1 : s.mem.readLE (sp+20) 4=v[1]!.toNat := key 1 (by decide)
  have k2 : s.mem.readLE (sp+16) 4=v[2]!.toNat := key 2 (by decide)
  have k3 : s.mem.readLE (sp+12) 4=v[3]!.toNat := key 3 (by decide)
  have k4 : s.mem.readLE (sp+8) 4=v[4]!.toNat := key 4 (by decide)
  have k5 : s.mem.readLE (sp+4) 4=v[5]!.toNat := key 5 (by decide)
  janus64_run until [0x210ca1]
  refine ⟨by simp [stable,rd210bc0,setRegF],?_⟩
  simp only [reverse4,add_BE,reg_BE]
  exact ⟨rfl,rfl,rfl⟩


theorem publish32 (s : State) (sp : Nat) (v : List Word) (z : W32.Vector)
    (pc : s.rip=0x2173df#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hi : sp+160≤2^47) (hw : s.mem.accessible sp 160 true)
    (key : Keys b32 s.mem sp v)
    (g : mirrors rd217350 s) (r : W32.inRegs rd217350 s z) :
    ReachesRet image 0x217453 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable rd217350.live s t ∧ t.regs 0=BitVec.ofNat 64 (wordBE (W32.feed v z) 0) ∧
      t.regs 1=BitVec.ofNat 64 (wordBE (W32.feed v z) 7) ∧
      t.mem=emit s.mem (sp+128) (W32.feed v z) 8 := by
  rcases z with ⟨z0,z1,z2,z3,z4,z5,z6,z7⟩
  simp only [W32.inRegs,rd217350] at r
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7⟩ := r
  have m3 := (g 3 2 (by decide)).trans r5
  have m12 := (g 12 10 (by decide)).trans r1
  have k0 : s.mem.readLE (sp+44) 4=v[0]!.toNat := key 0 (by decide)
  have k1 : s.mem.readLE (sp+40) 4=v[1]!.toNat := key 1 (by decide)
  have k2 : s.mem.readLE (sp+36) 4=v[2]!.toNat := key 2 (by decide)
  have k3 : s.mem.readLE (sp+32) 4=v[3]!.toNat := key 3 (by decide)
  have k4 : s.mem.readLE (sp+28) 4=v[4]!.toNat := key 4 (by decide)
  have k5 : s.mem.readLE (sp+24) 4=v[5]!.toNat := key 5 (by decide)
  have k6 : s.mem.readLE (sp+20) 4=v[6]!.toNat := key 6 (by decide)
  have k7 : s.mem.readLE (sp+16) 4=v[7]!.toNat := key 7 (by decide)
  janus64_run until [0x217453]
  refine ⟨by simp [stable,rd217350,setRegF],?_⟩
  simp only [reverse4,add_BE,reg_BE]
  exact ⟨rfl,rfl,rfl⟩

end Sha.Portable
end HarnessX86.Process
