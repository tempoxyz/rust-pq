import HarnessX86.OState32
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

def setup (pad : Bool) (m : Memory) (sp off : Nat) (v : List Word) :=
  if pad then
    let m := m.writeLE (sp+56) 8 (off+64)
    let m := m.writeLE (sp+12) 4 v[3]!.toNat
    m.writeLE (sp+8) 4 v[5]!.toNat
  else
    let m := m.writeLE (sp+84) 4 v[3]!.toNat
    let m := m.writeLE (sp+72) 4 v[2]!.toNat
    let m := m.writeLE (sp+12) 4 v[3]!.toNat
    let m := m.writeLE (sp+16) 4 v[0]!.toNat
    m.writeLE (sp+32) 8 (off+64)

def pending (pad : Bool) (m : Memory) (sp off : Nat) (v : List Word) :=
  m.readLE (sp+12) 4=v[3]!.toNat ∧
  if pad then m.readLE (sp+56) 8=off+64 ∧ m.readLE (sp+8) 4=v[5]!.toNat
  else m.readLE (sp+32) 8=off+64 ∧ m.readLE (sp+72) 4=v[2]!.toNat ∧
    m.readLE (sp+84) 4=v[3]!.toNat ∧ m.readLE (sp+16) 4=v[0]!.toNat ∧ Echo m sp v

theorem setup_ok (g : regs pad s sp a len off v) (sz : off+64<2^32) :
    let m := setup pad s.mem sp off v
    MemFrame s.mem m (before pad sp) ∧ fixed pad m sp a len ∧ pending pad m sp off v := by
  have h := g.2.2.2.1
  cases pad
  · obtain ⟨a1,a2⟩ := h
    obtain ⟨_,_,_,e1,e2,e3,e4⟩ := g.2.2.2.2
    simp only [setup,pending,fixed,Bool.false_eq_true,ite_false,Echo] at *
    constructor
    · iterate 5 apply memFrame_write_in _ _ _ _ (by simp [before] <;> intros <;> omega)
      exact MemFrame.refl _ _
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Thash.trim,
      Nat.mod_eq_of_lt (show off+64<256^8 by omega),e1,e2,e3,e4,a1,a2,true_and]
  · obtain ⟨a1,a2⟩ := h
    simp only [setup,pending,fixed,ite_true] at *
    constructor
    · iterate 3 apply memFrame_write_in _ _ _ _ (by simp [before] <;> intros <;> omega)
      exact MemFrame.refl _ _
    simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Thash.trim,
      Nat.mod_eq_of_lt (show off+64<256^8 by omega),a1,a2,true_and]

theorem pending.pass (p : pending pad m sp off v) (q : fixed pad m sp a len)
    (f : MemFrame m m1 [(sp-280,sp),(sp+104,sp+104+256)]) :
    fixed pad m1 sp a len ∧ pending pad m1 sp off v := by
  cases pad <;> simp only [fixed,pending,Echo,Bool.false_eq_true,ite_false,ite_true] at *
  all_goals
    simp only [and_assoc] at q p ⊢
    repeat' rw [f.readLE _ _ (by simp <;> omega)]
    exact ⟨q.1,q.2,p⟩

def Request (pad : Bool) := ∀ (s : State) (sp a len off : Nat) (v : List Word),
  s.rip=BitVec.ofNat 64 (header pad) → regs pad s sp a len off v → off+64≤len → len<2^32 →
  sp+360≤2^47 → 8≤sp → s.mem.accessible (sp-8) 368 true →
  ReachesRet image 0x20b3b0 s fun t =>
    t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+104) ∧
    t.regs 6=BitVec.ofNat 64 a ∧ t.regs 2=BitVec.ofNat 64 len ∧ t.regs 1=BitVec.ofNat 64 off ∧
    Saved t v ∧ t.mem=(setup pad s.mem sp off v).writeLE (sp-8) 8 (back pad)

theorem request0 : Request false := by
  intro s sp a len off v pc g ok sz hi lo hw
  obtain ⟨h4,h1,⟨r13,r5,r15,r8,r14,r9,r12,r3⟩,⟨p,_⟩,h2,h0,⟨h6,h10,h7,h11⟩,_⟩ := g
  change s.mem.readLE (sp+64) 8=a at p
  change s.rip=0x20b890#64 at pc
  janus64_run until [0x20b3b0]
  simp [setup,back,Saved,setRegF,r13,r15,r14,r12,r3,Seed.trim32] <;> bv_omega

theorem request1 : Request true := by
  intro s sp a len off v pc g ok sz hi lo hw
  obtain ⟨h4,h1,⟨r13,r5,r15,r8,r14,r9,r12,r3⟩,⟨p,_⟩,h10⟩ := g
  change s.mem.readLE (sp+72) 8=a at p
  change s.regs 10=BitVec.ofNat 64 len at h10
  change s.rip=0x20ba80#64 at pc
  janus64_run until [0x20b3b0]
  simp [setup,back,Saved,setRegF,r13,r15,r14,r12,r3,r5,Seed.trim32] <;> bv_omega

theorem request (pad : Bool) : Request pad := by cases pad;exact request0;exact request1


end Sha.Stream.S32
end HarnessX86.Process
