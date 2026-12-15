import HarnessX86.IEnter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}
variable {z : Args}

def safe (m : Memory) (sp : Nat) (v : List Word) :=
  m.readLE (sp+4) 4=v[1]!.toNat ∧ m.readLE (sp+8) 4=v[2]!.toNat ∧
  m.readLE (sp+12) 4=v[3]!.toNat

def stash (m : Memory) (sp : Nat) (v : List Word) :=
  let m := m.writeLE (sp+4) 4 v[1]!.toNat
  let m := m.writeLE (sp+8) 4 v[2]!.toNat
  m.writeLE (sp+12) 4 v[3]!.toNat

theorem stash_ok (m : Memory) (sp : Nat) (v : List Word) :
    MemFrame m (stash m sp v) [(sp+4,sp+16)] ∧ safe (stash m sp v) sp v := by
  unfold safe stash
  constructor
  · iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have sm (x : Word) : x.toNat%256^4=x.toNat := Nat.mod_eq_of_lt x.isLt
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,sm,true_and]

theorem link (s : State) (sp ct : Nat) (pc : s.rip=0x20b2af#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+128)) (h6 : s.regs 6=BitVec.ofNat 64 ct)
    (hi : sp+360≤2^47) (hc : ct+112≤2^47)
    (hw : s.mem.accessible sp 360 true) (hr : s.mem.accessible ct 112 false)
    (bv : Bank s.mem (ct+64) v) (hv : v.length=8) :
    ReachesRet image 0x20b2e0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp+128) ∧ t.regs 11=0#64 ∧
      W32.inRegs rd20b2e0 t (W32.beginState v) ∧ t.regs 9=BitVec.setWidth 64 v[0]! ∧
      t.mem=stash s.mem sp v := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := W32.bank_eight bv hv
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e f g h
  janus64_run until [0x20b2e0]
  simp [W32.inRegs,rd20b2e0,W32.beginState,stash,setRegF,Seed.trim32]

theorem finish (s : State) (sp d : Nat) (v : List Word) (r : W32.Vector)
    (pc : s.rip=0x20b36f#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+128))
    (h9 : s.regs 9=BitVec.setWidth 64 v[0]!) (b : safe s.mem sp v)
    (rv : W32.inRegs rd20b2e0 s r) (u : mirrors rd20b2e0 s)
    (dd : s.mem.readLE (sp+40) 8=d)
    (hi : sp+360≤2^47) (hd : d+16≤2^47) (hw : s.mem.accessible sp 360 true)
    (wd : s.mem.accessible d 16 true) :
    ReachesRet image 0x20b39b s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp+128) ∧
      t.mem=Portable.emit s.mem d (W32.feed v r) 4 := by
  obtain ⟨p4,p8,p12⟩ := b
  rcases r with ⟨a,b',c,x,e,f,g,h⟩
  simp only [W32.inRegs,rd20b2e0] at rv
  obtain ⟨r15,r8,r0,r6,_⟩ := rv
  have r12 := (u 12 8 (by decide)).trans r8
  janus64_run until [0x20b39b]
  simp [Portable.emit,Portable.wordBE,W32.feed,Seed.trim32,reverse4,Nat.add_comm]

end Sha.SmallPair
end HarnessX86.Process
