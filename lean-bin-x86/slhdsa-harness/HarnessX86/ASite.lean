import HarnessX86.ACommit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Append
open Arena
variable {m m1 m2 : Memory} {sp d origin credit ptr cap off n a len ret : Nat}
  {s t u : State} {rs : List (Nat × Nat)} {xs ys : Bytes}

/-- Appending one fixed-width string at the different inlined sites.
mode 0 keeps the pointer in a register, mode 1 reloads the header,
and mode 2 maintains a separate spill slot for the pointer. -/
structure Site where
  n : Nat
  d : Nat
  src : Nat
  pc : Nat
  ret : Nat
  put : Nat
  done : Nat
  lr : Nat
  pr : Nat
  mode : Nat
  cache : Nat
  lk : Nat
  aux : Nat
  kept : List Nat
  reload : List (Nat × Nat)

abbrev secret16 : Site :=
  ⟨16,0,456,0x21a1e8,0x21a2d6,0x21a1f9,0x21a20f,3,5,0,8,16,0,[12,13,14,15],[]⟩
abbrev sibling16 : Site :=
  ⟨16,0,160,0x21a261,0x21a2b4,0x21a26e,0x21a289,3,5,1,8,16,0,[12,13,14,15],[]⟩
abbrev chain16 : Site :=
  ⟨16,0,160,0x219d5d,0x219dc6,0x219d72,0x219d9e,6,0,2,440,136,0,[3,5,14,15],[(13,88),(12,104),(2,64)]⟩
abbrev xmss16 : Site :=
  ⟨16,160,512,0x219e5e,0x219eb7,0x219e6f,0x219e90,12,14,1,168,176,5,[3,5,13,15],[]⟩
abbrev secret24 : Site :=
  ⟨24,32,176,0x21dd87,0x21dea3,0x21dd99,0x21ddbc,3,5,0,40,48,0,[12,13,14,15],[]⟩
abbrev sibling24 : Site :=
  ⟨24,32,224,0x21de11,0x21de7f,0x21de1f,0x21de4c,3,5,1,40,48,0,[12,13,14,15],[(9,8)]⟩
abbrev chain24 : Site :=
  ⟨24,200,224,0x21d89b,0x21d915,0x21d8b1,0x21d8e5,6,1,2,80,120,0,[3,5,14,15],[(13,24),(12,96)]⟩
abbrev xmss24 : Site :=
  ⟨24,512,224,0x21d9b9,0x21da29,0x21d9ca,0x21d9f9,14,13,1,520,528,0,[3,5,12,15],[]⟩
abbrev secret32 : Site :=
  ⟨32,48,544,0x2216c5,0x2217e2,0x2216d7,0x2216fc,3,13,0,56,64,0,[5,12,14,15],[]⟩
abbrev sibling32 : Site :=
  ⟨32,48,208,0x221751,0x2217b9,0x22175f,0x221788,3,13,0,56,64,0,[5,12,14,15],[(9,0)]⟩
abbrev chain32 : Site :=
  ⟨32,184,208,0x2211bb,0x221238,0x2211d4,0x22120b,6,0,2,440,128,0,[3,12,14,15],[(13,16),(5,88)]⟩
abbrev xmss32 : Site :=
  ⟨32,544,208,0x2212d7,0x221342,0x2212e8,0x221318,12,13,1,552,560,0,[3,5,14,15],[]⟩

def keep (q : Site) (s t : State) := ∀ r ∈ q.kept, t.regs r = s.regs r

def reload (q : Site) (s t : State) (sp : Nat) := ∀ r i, (r,i) ∈ q.reload →
  t.regs r = BitVec.ofNat 64 (s.mem.readLE (sp+i) 8)

def inputs (q : Site) (s : State) (sp ptr len : Nat) :=
  (q.mode=0 → s.regs q.pr = BitVec.ofNat 64 ptr) ∧
  (q.mode=2 → s.mem.readLE (sp+q.cache) 8 = ptr) ∧
  (q.mode=2 → s.mem.readLE (sp+q.lk) 8 = len) ∧
  (q.mode≠2 → s.regs q.lr = BitVec.ofNat 64 len) ∧
  (q.aux≠0 → s.regs q.aux = BitVec.ofNat 64 (sp+q.d))

def prior (q : Site) (s : State) (sp ptr len : Nat) :=
  s.regs q.lr = BitVec.ofNat 64 len ∧
  (q.mode=0 → s.regs q.pr = BitVec.ofNat 64 ptr) ∧ (q.mode=2 → s.mem.readLE (sp+q.cache) 8 = ptr)

def live (q : Site) (s t : State) (sp ptr len : Nat) :=
  t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs q.pr = BitVec.ofNat 64 ptr ∧
  t.regs q.lr = BitVec.ofNat 64 len ∧ keep q s t ∧ reload q s t sp

def cachePtr (q : Site) (sp ptr : Nat) (m : Memory) :=
  if q.mode=2 then m.writeLE (sp+q.cache) 8 ptr else m

def area (q : Site) (sp origin : Nat) :=
  [(sp-120,sp),(sp+q.d,sp+q.d+24),(sp+q.cache,sp+q.cache+8),(Arena.base+origin,cursor+8)]

structure Layout (q : Site) : Prop where
  width : 8 ≤ q.n ∧ q.n ≤ 32
  d : q.d+24 ≤ 640
  src : q.src+q.n ≤ 640
  separate : q.src+q.n ≤ q.d ∨ q.d+24 ≤ q.src
  top : q.cache+8 ≤ 640
  skip : q.mode=2 → q.cache+8 ≤ q.d ∨ q.d+24 ≤ q.cache
  distinct : q.cache+8 ≤ q.src ∨ q.src+q.n ≤ q.cache
  ret : q.ret < 2^47
  stable : ∀ r ∈ q.kept, r=3 ∨ r=5 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15
  reads : ∀ r i, (r,i) ∈ q.reload → (i+8 ≤ q.d ∨ q.d+24 ≤ i) ∧ (i+8 ≤ q.cache ∨ q.cache+8 ≤ i)

macro "append_layout" : tactic => `(tactic| (
  constructor <;> first | decide | (simp <;> intros <;> omega)))

theorem layoutSecret16 : Layout secret16 := by append_layout
theorem layoutSibling16 : Layout sibling16 := by append_layout
theorem layoutChain16 : Layout chain16 := by append_layout
theorem layoutXmss16 : Layout xmss16 := by append_layout
theorem layoutSecret24 : Layout secret24 := by append_layout
theorem layoutSibling24 : Layout sibling24 := by append_layout
theorem layoutChain24 : Layout chain24 := by append_layout
theorem layoutXmss24 : Layout xmss24 := by append_layout
theorem layoutSecret32 : Layout secret32 := by append_layout
theorem layoutSibling32 : Layout sibling32 := by append_layout
theorem layoutChain32 : Layout chain32 := by append_layout
theorem layoutXmss32 : Layout xmss32 := by append_layout

end Append
end HarnessX86.Process
