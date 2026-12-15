import HarnessX86.OBegin32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

def copyOut (pad : Bool) (m : Memory) (sp : Nat) (v : List Word) :=
  if pad then
    let m := m.writeLE (sp+48) 4 v[2]!.toNat
    let m := m.writeLE (sp+32) 4 v[6]!.toNat
    m.writeLE (sp+24) 4 v[7]!.toNat
  else m

def stashed (pad : Bool) (m : Memory) (sp off : Nat) (v : List Word) :=
  pending pad m sp off v ∧ (pad=true →
    m.readLE (sp+48) 4=v[2]!.toNat ∧ m.readLE (sp+32) 4=v[6]!.toNat ∧
    m.readLE (sp+24) 4=v[7]!.toNat)

def hold (pad : Bool) (s : State) (v : List Word) :=
  if pad then s.regs 5=BitVec.setWidth 64 v[1]! ∧ s.regs 13=BitVec.setWidth 64 v[0]! ∧
    s.regs 14=BitVec.setWidth 64 v[4]!
  else s.regs 10=BitVec.setWidth 64 v[1]! ∧ s.regs 11=BitVec.setWidth 64 v[5]!

theorem hold.pass (h : hold pad s v) (c : stable (body pad).live s t) : hold pad t v := by
  cases pad
  · exact ⟨(c 10 (by decide)).trans h.1,(c 11 (by decide)).trans h.2⟩
  · exact ⟨(c 5 (by decide)).trans h.1,(c 13 (by decide)).trans h.2.1,(c 14 (by decide)).trans h.2.2⟩

theorem copyOut_ok (q : fixed pad m sp a len) (p : pending pad m sp off v) :
    MemFrame m (copyOut pad m sp v) (after pad sp) ∧ fixed pad (copyOut pad m sp v) sp a len ∧
    stashed pad (copyOut pad m sp v) sp off v := by
  cases pad
  · exact ⟨MemFrame.refl _ _,q,p,by intro h;contradiction⟩
  obtain ⟨w1,w2⟩ := q
  obtain ⟨p1,p2,p3⟩ := p
  simp only [copyOut,stashed,pending,fixed,ite_true] at *
  constructor
  · iterate 3 apply memFrame_write_in _ _ _ _ (by simp [after] <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Thash.trim,
    p1,p2,p3,w1,w2,true_and,implies_true]

theorem readBack (pad : Bool) (s : State) (sp off : Nat) (v : List Word)
    (pc : s.rip=BitVec.ofNat 64 (back pad)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hi : sp+360≤2^47) (hw : s.mem.accessible sp 360 true)
    (r : Saved s v) (p : pending pad s.mem sp off v) :
    ReachesRet image (BitVec.ofNat 64 (body pad).head) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs (body pad).idx=0#64 ∧
      W32.inRegs (body pad) t (W32.beginState v) ∧ hold pad t v ∧ t.mem=copyOut pad s.mem sp v := by
  obtain ⟨r13,r5,r15,r14,r12,r3⟩ := r
  cases pad
  · obtain ⟨p12,_,_,_,_,_,p56,_⟩ := p
    change s.rip=0x20b8b9#64 at pc
    change ReachesRet image 0x20b8d0 s _
    janus64_run until [0x20b8d0]
    simp [hold,body,rd20b8d0,W32.inRegs,W32.beginState,setRegF,r13,r15,r14,r12,r3,copyOut]
  · obtain ⟨p12,_,p8⟩ := p
    change s.rip=0x20baae#64 at pc
    change ReachesRet image 0x20bae0 s _
    janus64_run until [0x20bae0]
    simp [hold,body,rd20bae0,W32.inRegs,W32.beginState,setRegF,r13,r5,r14,r15,copyOut,Seed.trim32]

theorem rounds_ok (pad : Bool) : W32.Body (body pad) := by
  cases pad;exact round20b8d0;exact round20bae0


end Sha.Stream.S32
end HarnessX86.Process
