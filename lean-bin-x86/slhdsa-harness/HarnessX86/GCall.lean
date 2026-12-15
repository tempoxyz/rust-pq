import HarnessX86.GSeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

def Preliminary (k : Variant) (s : State) (sp d h : Nat) :=
  s.regs 3=BitVec.ofNat 64 (sp+k.gap+128) ∧ s.regs 14=BitVec.ofNat 64 (sp+k.gap) ∧
  s.regs 15=BitVec.ofNat 64 (sp+k.frame) ∧ s.regs 5=BitVec.ofNat 64 h ∧
  s.regs 12=BitVec.ofNat 64 (d-1) ∧ s.regs 13=BitVec.ofNat 64 (sp+k.seed)

theorem Preliminary.pass {h : Nat} (g : Preliminary k s sp d h) (v : saved s t) :
    Preliminary k t sp d h := by
  unfold Preliminary
  rw [v.r3,v.r14,v.r15,v.r5,v.r12,v.r13];exact g

def First (k : Variant) (entry back : Nat) :=
  ∀ (s : State) (sp d h : Nat), s.rip=BitVec.ofNat 64 k.entry → Regs k s sp d h →
    1≤d → d≤22 → h≤9 → 8≤sp → sp+k.gap+192≤2^47 →
    s.mem.accessible (sp-8) (k.frame+8) true →
    ReachesRet image (BitVec.ofNat 64 entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+k.seed) ∧
      t.regs 6=BitVec.ofNat 64 (src+2*k.n) ∧ Preliminary k t sp d h ∧
      t.mem=(savedMem k s sp).writeLE (sp-8) 8 back

def Next (k : Variant) (back : Nat) :=
  ∀ (s : State) (sp : Nat) (p : Spec.Params), s.rip=BitVec.ofNat 64 back →
    s.regs 4=BitVec.ofNat 64 sp → Preliminary k s sp p.d p.hp →
    p.d≤22 → p.hp≤9 → 8≤sp → sp+k.gap+192≤2^47 → s.mem.accessible (sp-8) 12 true →
    ReachesRet image (BitVec.ofNat 64 k.node.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ X.Regs (args k sp p) t 0 p.hp ∧ persist k sp t ∧
      t.mem=(s.mem.writeLE sp 4 (p.d-1)).writeLE (sp-8) 8 k.nodeRet

macro "key_init " k:term " toPC " a:term : tactic => `(tactic| (
  rintro s sp d h pc ⟨r4,r7,r6,r2,r1,r8⟩ ld hd hh lo hi hw
  simp [$k:term,src,Nat.add_assoc] at r4 r2 r1 r8 pc hi hw ⊢
  janus64_run until [$a:term]
  simp [Preliminary,savedMem,setRegF,r1,r2,r8,Nat.add_assoc]
  all_goals repeat' first | constructor | bv_omega | rfl))

macro "key_next " k:term " toPC " a:term : tactic => `(tactic| (
  rintro s sp p pc h4 ⟨r3,r14,r15,r5,r12,r13⟩ hd hh lo hi hw
  simp [$k:term,Nat.add_assoc] at r3 r14 r15 r13 hi
  change ReachesRet image ($a:term : W64) s _
  janus64_run until [$a:term]
  have small : p.d-1<4294967296 := by omega
  refine ⟨by bv_omega,?_,?_,?_⟩
  · constructor <;> simp [args,$k:term,setRegF,r15,r5,r13] <;> bv_omega
  · simp [persist,$k:term,setRegF,r3,r14,r15]
  · simp [$k:term,Nat.mod_eq_of_lt small]))

theorem first24 : First g24 0x20e630 0x218e94 := by key_init g24 toPC 0x20e630
theorem next24 : Next g24 0x218e94 := by key_next g24 toPC 0x210d40

theorem first32 : First g32 0x214cd0 0x218f84 := by key_init g32 toPC 0x214cd0
theorem next32 : Next g32 0x218f84 := by key_next g32 toPC 0x217500

end Sha.Gen
end HarnessX86.Process
