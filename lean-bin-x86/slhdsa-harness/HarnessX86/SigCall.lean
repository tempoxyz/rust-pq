import HarnessX86.Wire
import HarnessX86.WithContext
import HarnessX86.VConstants
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Signing
open Arena
variable {s t u : State} {m m1 : Memory} {p : Spec.Params} {sk rand msg ctx sig : Bytes}
  {id par ret pc wrap after sp ptr cp pm n cap off len a : Nat}

/-- Common framing for the sign arm. sp is RSP in harness_main. The
with_context frame lies below it; the final JMP reuses the original CALL's
return address. The context vector is distinct from the output at sp. -/
abbrev start (n : Nat) := Wire.start (4*n) n
abbrev ctxPtr (n : Nat) := Wire.ctxPtr (4*n) n

def pushes (s : State) (sp ret after : Nat) :=
  ((s.mem.writeLE (sp-8) 8 ret).writeLE (sp-16) 8 (s.regs 3).toNat).writeLE (sp-56) 8 after

def Invoke (id n ret after : Nat) : Prop :=
  ∀ (s : State) (sp ml cl : Nat), s.rip=BitVec.ofNat 64 (target id) →
    s.regs 0=1#64 → s.regs 10=BitVec.ofNat 64 (3+4*n+n+cl+ml) →
    s.regs 4=BitVec.ofNat 64 sp → cl<256 → 3+4*n+n+cl+ml<inputSize →
    s.mem.readLE (start n) 1=cl → s.mem.accessible (start n) 1 false →
    56≤sp → sp≤2^47 → s.mem.accessible (sp-56) 56 true →
    ReachesRet image 0x223e60 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-56) ∧ t.regs 3=BitVec.ofNat 64 sp ∧
      t.regs 7=BitVec.ofNat 64 (sp-40) ∧ t.regs 6=BitVec.ofNat 64 (ctxPtr n+cl) ∧
      t.regs 2=BitVec.ofNat 64 ml ∧ t.regs 1=BitVec.ofNat 64 (ctxPtr n) ∧
      t.regs 8=BitVec.ofNat 64 cl ∧ t.mem=pushes s sp ret after

macro "sign_invoke" : tactic => `(tactic| (
  intro s sp ml cl pc h0 h10 h4 hc len bytel rd lo hi wr
  simp only [start,Wire.start,Wire.data,inputBase,inputSize,Nat.reduceMul,Nat.reduceAdd] at h10 len bytel rd
  simp only [ctxPtr,Wire.ctxPtr,Wire.start,Wire.data,inputBase,Nat.reduceMul,Nat.reduceAdd]
  janus64_run until [0x223e60]
  all_goals exact ⟨by bv_omega,by bv_omega,by bv_omega,by bv_omega,by bv_omega,rfl⟩))

def Tail (after par pc : Nat) : Prop :=
  ∀ (s : State) (sp ptr len : Nat), s.rip=BitVec.ofNat 64 after →
    s.regs 4=BitVec.ofNat 64 (sp-48) → s.regs 3=BitVec.ofNat 64 sp →
    48≤sp → sp≤2^47 → s.mem.accessible (sp-48) 48 true →
    s.mem.readLE (sp-32) 8=ptr → s.mem.readLE (sp-24) 8=len →
    ReachesRet image (BitVec.ofNat 64 pc) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 sp ∧
      t.regs 6=BitVec.ofNat 64 par ∧ t.regs 2=BitVec.ofNat 64 ptr ∧
      t.regs 1=BitVec.ofNat 64 len ∧ t.mem=s.mem

macro "sign_tail " dst:num : tactic => `(tactic| (
  intro s sp ptr len pc h4 h3 lo hi wr hp hl
  have p1 : sp-48+16=sp-32 := by omega
  have p2 : sp-48+24=sp-24 := by omega
  janus64_run [p1,p2] until [$dst]
  all_goals first | rfl | bv_omega))

def Send (ret : Nat) : Prop :=
  ∀ (s : State) (sp ptr cap len : Nat), s.rip=BitVec.ofNat 64 ret →
    s.regs 4=BitVec.ofNat 64 sp → sp+24≤2^47 → cap≤limit → s.mem.accessible sp 24 true →
    s.mem.readLE sp 8=cap → s.mem.readLE (sp+8) 8=ptr → s.mem.readLE (sp+16) 8=len →
    ReachesRet image 0x204aa3 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 7=BitVec.ofNat 64 ptr ∧ t.regs 6=BitVec.ofNat 64 len ∧
      t.mem=s.mem

macro "sign_send " bad:num : tactic => `(tactic| (
  intro s sp ptr cap len pc h4 hi size wr hcap hp hl
  unfold limit at size
  janus64_run until [0x204aa3,$bad]
  all_goals first | rfl | bv_omega))

end Signing
end HarnessX86.Process
