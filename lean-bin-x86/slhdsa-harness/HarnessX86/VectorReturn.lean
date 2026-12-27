import HarnessX86.VectorEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

namespace Method
variable {q : Method} {len plus : Nat}

def header (m : Memory) (d p c : Nat) := (m.writeLE (d+8) 8 p).writeLE d 8 c

def kept (q : Method) (s t : State) : Prop :=
  t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧ t.regs 15 = s.regs 15 ∧
    (q ≠ .one8 → t.regs 5 = s.regs 5)

theorem kept.afterCall (h : kept q s t) (p : saved t u) : kept q s u :=
  ⟨p.r12.trans h.1,p.r13.trans h.2.1,p.r15.trans h.2.2.1,fun a => p.r5.trans (h.2.2.2 a)⟩

theorem kept.trans (h : kept q s t) (p : kept q t u) : kept q s u :=
  ⟨p.1.trans h.1,p.2.1.trans h.2.1,p.2.2.1.trans h.2.2.1,fun a => (p.2.2.2 a).trans (h.2.2.2 a)⟩

def Install (q : Method) : Prop :=
  ∀ (s : State) (sp d ptr cap : Nat), s.rip = BitVec.ofNat 64 q.after →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 3 = BitVec.ofNat 64 d →
    s.regs 14 = BitVec.ofNat 64 cap → (q = .one8 → s.regs 5 = BitVec.ofNat 64 (sp+48)) →
    s.mem.readLE (sp+q.buffer) 4 = 0 → s.mem.readLE (sp+q.buffer+8) 8 = ptr →
    sp+q.frame ≤ d → d+16 ≤ 2^47 → cap ≤ limit → ptr < 2^47 →
    s.mem.accessible sp q.frame true → s.mem.accessible d 16 true →
    ReachesRet image (BitVec.ofNat 64 q.commit) s fun t =>
      t.regs 4 = s.regs 4 ∧ kept q s t ∧ t.mem = header s.mem d ptr cap

theorem install_one8 : Install .one8 := by
  intro s sp d ptr cap pc h4 h3 h14 bp z p lo hi hc hp hw hd
  have h5 := bp rfl
  simp [after,commit,buffer,frame,limit] at pc z p lo hc hw ⊢
  janus64_run until [0x205bd4,0x205bdd]
  all_goals first | omega | simp [kept,header,setRegF]

theorem install_one32 : Install .one32 := by
  intro s sp d ptr cap pc h4 h3 h14 _ z p lo hi hc hp hw hd
  simp [after,commit,buffer,frame,limit] at pc z p lo hc hw ⊢
  janus64_run until [0x2089dc,0x2089e4]
  all_goals first | omega | simp [kept,header,setRegF]

macro "install_reserve" : tactic => `(tactic| (
  intro s sp d ptr cap pc h4 h3 h14 _ z p lo hi hc hp hw hd
  simp [after,commit,buffer,frame,limit] at pc z p lo hc hw ⊢
  janus64_run until [0x208a5f,0x208a6e]
  all_goals first | omega | simp [kept,header,setRegF]))

theorem install_reserve8 : Install .reserve8 := by install_reserve
theorem install_reserve32 : Install .reserve32 := by install_reserve

def Close (q : Method) : Prop :=
  ∀ (s t : State) (sp ret : Nat), t.rip = BitVec.ofNat 64 q.commit →
    t.regs 4 = BitVec.ofNat 64 sp → sp+q.frame ≤ 2^47 → ret < 2^47 →
    t.mem.accessible sp q.frame true → slots s t.mem (sp+q.savedAt) q.pushes →
    t.mem.readLE (sp+q.frame-8) 8 = ret → kept q s t →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+q.frame) ∧ saved s u ∧ u.mem = t.mem

theorem close_one8 : Close .one8 := by
  rintro s t sp ret pc h4 hs hr hw savedSlots ra ⟨r12,r13,r15,basePtr⟩
  have r3 := savedSlots 0 3 rfl
  have r14 := savedSlots 1 14 rfl
  have r5 := savedSlots 2 5 rfl
  simp [frame,savedAt,commit,Nat.add_assoc] at pc hs hw r3 r14 r5 ra ⊢
  janus64_run
  all_goals simp [saved,setRegF,r12,r13,r15] <;> bv_omega

theorem close_one32 : Close .one32 := by
  rintro s t sp ret pc h4 hs hr hw savedSlots ra ⟨r12,r13,r15,basePtr⟩
  have r3 := savedSlots 0 3 rfl
  have r14 := savedSlots 1 14 rfl
  have r5 := basePtr (by decide)
  simp [frame,savedAt,commit,Nat.add_assoc] at pc hs hw r3 r14 r5 ra ⊢
  janus64_run
  all_goals simp [saved,setRegF,r12,r13,r15,r5] <;> bv_omega

theorem close_reserve8 : Close .reserve8 := by
  rintro s t sp ret pc h4 hs hr hw savedSlots ra ⟨r12,r13,r15,basePtr⟩
  have r3 := savedSlots 0 3 rfl
  have r14 := savedSlots 1 14 rfl
  have r5 := basePtr (by decide)
  simp [frame,savedAt,commit,Nat.add_assoc] at pc hs hw r3 r14 r5 ra ⊢
  janus64_run
  all_goals simp [saved,setRegF,r12,r13,r15,r5] <;> bv_omega

theorem close_reserve32 : Close .reserve32 := by
  rintro s t sp ret pc h4 hs hr hw savedSlots ra ⟨r12,r13,r15,basePtr⟩
  have r3 := savedSlots 0 3 rfl
  have r14 := savedSlots 1 14 rfl
  have r5 := basePtr (by decide)
  simp [frame,savedAt,commit,Nat.add_assoc] at pc hs hw r3 r14 r5 ra ⊢
  janus64_run
  all_goals simp [saved,setRegF,r12,r13,r15,r5] <;> bv_omega

end Method

end Arena
end HarnessX86.Process
