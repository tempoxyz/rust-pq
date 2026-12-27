import HarnessX86.ArenaRun
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

/-- The compiler emits two grow_one instantiations and one common reserve
path. The latter has two layout arguments, both fixed by its call sites. -/
inductive Method where
  | one8 | one32 | reserve8 | reserve32
  deriving DecidableEq

namespace Method
abbrev kind : Method → Kind
  | .one8 => .fast
  | .reserve8 => .byte
  | _ => .word
abbrev frame : Method → Nat
  | .one8 => 64
  | _ => 48
abbrev pushes : Method → List Nat
  | .one8 => [3,14,5]
  | _ => [3,14]
abbrev savedAt : Method → Nat
  | .one8 => 32
  | _ => 24
abbrev buffer : Method → Nat
  | .one8 => 8
  | _ => 0
abbrev entry : Method → Nat
  | .one8 => 0x205b90
  | .one32 => 0x208990
  | _ => 0x208a00
abbrev after : Method → Nat
  | .one8 => 0x205bc3
  | .one32 => 0x2089ca
  | _ => 0x208a4d
abbrev commit : Method → Nat
  | .one8 => 0x205bd4
  | .one32 => 0x2089dc
  | _ => 0x208a5f
abbrev minCap : Method → Nat
  | .one8 | .reserve8 => 8
  | _ => 4
def alloc (q : Method) (old req : Nat) := max (max (old+old) req) q.minCap
def args (q : Method) (s : State) (len plus : Nat) := match q with
  | .one8 | .one32 => len = 0 ∧ plus = 0
  | .reserve8 => s.regs 6 = BitVec.ofNat 64 len ∧ s.regs 2 = BitVec.ofNat 64 plus ∧
      s.regs 1 = 1 ∧ s.regs 8 = 1
  | .reserve32 => s.regs 6 = BitVec.ofNat 64 len ∧ s.regs 2 = BitVec.ofNat 64 plus ∧
      s.regs 1 = 4 ∧ s.regs 8 = 4

def launch (q : Method) (s : State) (sp : Nat) :=
  (spill s (sp+q.savedAt) q.pushes).writeLE (sp-8) 8 q.after

def Open (q : Method) : Prop :=
  ∀ (s : State) (sp d old ptr len plus : Nat), s.rip = BitVec.ofNat 64 q.entry →
    s.regs 4 = BitVec.ofNat 64 (sp+q.frame-8) → s.regs 7 = BitVec.ofNat 64 d →
    q.args s len plus → s.mem.readLE d 8 = old → s.mem.readLE (d+8) 8 = ptr →
    old ≤ limit → len+plus ≤ limit → ptr < 2^47 → sp+q.frame ≤ d → d+16 ≤ 2^47 → 8 ≤ sp →
    s.mem.accessible (sp-8) q.frame true → s.mem.accessible d 16 true →
    let cap := q.alloc old (len+plus)
    ReachesRet image (BitVec.ofNat 64 q.kind.entry) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+q.buffer) ∧
      t.regs 6 = BitVec.ofNat 64 old ∧ t.regs 2 = BitVec.ofNat 64 ptr ∧
      t.regs 1 = BitVec.ofNat 64 cap ∧ q.kind.Layout t ∧ t.regs 3 = s.regs 7 ∧
      t.regs 14 = BitVec.ofNat 64 cap ∧ t.regs 12 = s.regs 12 ∧ t.regs 13 = s.regs 13 ∧
      t.regs 15 = s.regs 15 ∧ (q ≠ .one8 → t.regs 5 = s.regs 5) ∧
      (q = .one8 → t.regs 5 = BitVec.ofNat 64 (sp+48)) ∧ t.mem = q.launch s sp

theorem open_one8 : Open .one8 := by
  rintro s sp d old ptr len plus pc h4 h7 ⟨rfl,rfl⟩ ho hp hcap hl hptr d0 d1 lo hw ha
  simp [entry,frame,kind,Kind.entry,buffer,limit] at pc h4 hcap hl d0 hw ⊢
  janus64_run until [0x205aa0]
  all_goals try omega
  all_goals simp [alloc,minCap,Kind.Layout,launch,savedAt,after,spill] <;>
    repeat' first | apply And.intro | split | rfl | bv_omega

theorem open_one32 : Open .one32 := by
  rintro s sp d old ptr len plus pc h4 h7 ⟨rfl,rfl⟩ ho hp hcap hl hptr d0 d1 lo hw ha
  simp [entry,frame,kind,Kind.entry,buffer,limit] at pc h4 hcap hl d0 hw ⊢
  janus64_run until [0x20c370]
  all_goals try omega
  all_goals simp [alloc,minCap,Kind.Layout,setRegF,launch,savedAt,after,spill] <;>
    repeat' first | apply And.intro | split | rfl | bv_omega

theorem open_reserve8 : Open .reserve8 := by
  rintro s sp d old ptr len plus pc h4 h7 ⟨h6,h2,h1,h8⟩ ho hp hcap hl hptr d0 d1 lo hw ha
  simp [entry,frame,kind,Kind.entry,buffer,limit] at pc h4 hcap hl d0 hw ⊢
  janus64_run until [0x20c370,0x208a67]
  all_goals try omega
  all_goals simp [alloc,minCap,Kind.Layout,setRegF,launch,savedAt,after,spill] <;>
    repeat' first | apply And.intro | split | rfl | bv_omega

theorem open_reserve32 : Open .reserve32 := by
  rintro s sp d old ptr len plus pc h4 h7 ⟨h6,h2,h1,h8⟩ ho hp hcap hl hptr d0 d1 lo hw ha
  simp [entry,frame,kind,Kind.entry,buffer,limit] at pc h4 hcap hl d0 hw ⊢
  janus64_run until [0x20c370,0x208a67]
  all_goals try omega
  all_goals simp [alloc,minCap,Kind.Layout,setRegF,launch,savedAt,after,spill] <;>
    repeat' first | apply And.intro | split | rfl | bv_omega

end Method

end Arena
end HarnessX86.Process
