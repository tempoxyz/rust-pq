import HarnessX86.UConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA256 (Word schedule compress blockAt)
open Digest.D32 (run)
variable {v : List Word} {o target : Nat}

def Live (s : State) (v : List Word) :=
  s.regs 6=BitVec.setWidth 64 v[0]! ∧
  s.regs 14=BitVec.setWidth 64 v[1]! ∧
  s.regs 15=BitVec.setWidth 64 v[2]! ∧
  s.regs 13=BitVec.setWidth 64 v[3]! ∧
  s.regs 3=BitVec.setWidth 64 v[4]! ∧
  s.regs 5=BitVec.setWidth 64 v[5]! ∧
  s.regs 12=BitVec.setWidth 64 v[6]! ∧
  s.regs 2=BitVec.setWidth 64 v[7]!

def Saved6 (s : State) (v : List Word) :=
  s.regs 14=BitVec.setWidth 64 v[1]! ∧
  s.regs 15=BitVec.setWidth 64 v[2]! ∧
  s.regs 13=BitVec.setWidth 64 v[3]! ∧
  s.regs 3=BitVec.setWidth 64 v[4]! ∧
  s.regs 5=BitVec.setWidth 64 v[5]! ∧
  s.regs 12=BitVec.setWidth 64 v[6]!

theorem Saved6.next (h : Saved6 s v) (c : saved s t) : Saved6 t v :=
  ⟨c.r14.trans h.1,
    c.r15.trans h.2.1,
    c.r13.trans h.2.2.1,
    c.r3.trans h.2.2.2.1,
    c.r5.trans h.2.2.2.2.1,
    c.r12.trans h.2.2.2.2.2⟩

def Waiting (m : Memory) (sp i : Nat) (v : List Word) :=
  m.readLE (sp+8) 4=v[7]!.toNat ∧ m.readLE (sp+12) 4=v[0]!.toNat ∧
  m.readLE (sp+48) 8=64*i

def Stashed (m : Memory) (sp i : Nat) (v : List Word) :=
  Waiting m sp i v ∧
  m.readLE (sp+28) 4=v[1]!.toNat ∧
  m.readLE (sp+32) 4=v[2]!.toNat ∧
  m.readLE (sp+36) 4=v[3]!.toNat ∧
  m.readLE (sp+24) 4=v[4]!.toNat ∧
  m.readLE (sp+20) 4=v[5]!.toNat ∧
  m.readLE (sp+16) 4=v[6]!.toNat

def scratch1 (m : Memory) (sp i : Nat) (v : List Word) :=
  let m := m.writeLE (sp+8) 4 v[7]!.toNat
  let m := m.writeLE (sp+12) 4 v[0]!.toNat
  m.writeLE (sp+48) 8 (64*i)

def scratch2 (m : Memory) (sp : Nat) (v : List Word) :=
  let m := m.writeLE (sp+28) 4 v[1]!.toNat
  let m := m.writeLE (sp+32) 4 v[2]!.toNat
  let m := m.writeLE (sp+36) 4 v[3]!.toNat
  let m := m.writeLE (sp+20) 4 v[5]!.toNat
  let m := m.writeLE (sp+16) 4 v[6]!.toNat
  let m := m.writeLE (sp+24) 4 v[4]!.toNat
  m

theorem load16 (s : State) (sp ct : Nat) (pc : s.rip=0x20af37#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h3 : s.regs 3=BitVec.ofNat 64 ct)
    (h1 : s.regs 1=0#64) (hi : ct+96≤2^47) (hr : s.mem.accessible (ct+64) 32 false)
    (bv : Bank s.mem (ct+64) v) (hv : v.length=8) :
    ReachesRet image 0x20af60 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=0#64 ∧ Live t v ∧ t.mem=s.mem := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := W32.bank_eight bv hv
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e f g h
  janus64_run until [0x20af60]
  simp [Live,setRegF]

theorem forward16 (s : State) (sp i : Nat) (pc : s.rip=0x20af60#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h1 : s.regs 1=BitVec.ofNat 64 (64*i))
    (lo : 8≤sp) (hi : sp+952≤2^47) (hw : s.mem.accessible (sp-8) 960 true)
    (r : Live s v) (ix : i<10) :
    ReachesRet image 0x20b3b0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+696) ∧
      t.regs 6=BitVec.ofNat 64 (sp+56) ∧ t.regs 2=640#64 ∧ t.regs 1=BitVec.ofNat 64 (64*i) ∧
      Saved6 t v ∧ t.mem=(scratch1 s.mem sp i v).writeLE (sp-8) 8 0x20af84 := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := r
  janus64_run until [0x20b3b0]
  simp [Saved6,setRegF,b,c,d,e,f,g,scratch1,Seed.trim32]
  all_goals repeat' first | constructor | bv_omega

theorem open16 (s : State) (sp i : Nat) (pc : s.rip=0x20af84#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hi : sp+952≤2^47)
    (hw : s.mem.accessible sp 952 true) (r : Saved6 s v) (wait : Waiting s.mem sp i v) :
    ReachesRet image 0x20afc0 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 8=0#64 ∧
      W32.inRegs rd20afc0 t (W32.beginState v) ∧ t.mem=scratch2 s.mem sp v := by
  obtain ⟨b,c,d,e,f,g⟩ := r
  obtain ⟨h,a,_⟩ := wait
  janus64_run until [0x20afc0]
  simp [W32.inRegs,rd20afc0,W32.beginState,setRegF,b,c,d,f,scratch2,Seed.trim32]

end Sha.Thash
end HarnessX86.Process
