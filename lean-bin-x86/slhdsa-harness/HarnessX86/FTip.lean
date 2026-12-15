import HarnessX86.FStart
import HarnessX86.FCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

structure Tip (f : F) : Prop where
  path : Path f
  first : ∃ pc, Start f pc ∧ ToLeaf f pc
  hash : f.hash.Code
  idx : f.aa+208 ≤ f.idx ∧ f.idx+8 ≤ f.bb
  pair : f.x+f.n ≤ f.idx

theorem tip16 : Tip f16 :=
  ⟨path16,⟨_,startOf layout16 idx16 times16,call16⟩,hash16_code,by decide,by decide⟩
theorem tip24 : Tip f24 :=
  ⟨path24,⟨_,startOf layout24 idx24 times24,call24⟩,hash24_code,by decide,by decide⟩
theorem tip32 : Tip f32 :=
  ⟨path32,⟨_,startOf layout32 idx32 times32,call32⟩,hash32_code,by decide,by decide⟩

def localLeaf (f : F) (sp : Nat) :=
  [(sp-8,sp),(sp+f.aa,sp+f.aa+28),(sp+40,sp+48),(sp+f.idx,sp+f.idx+8)]

theorem Tip.facts (c : Tip f) (e : Space f z m) (hi : i < 35) (hj : j < 2^32) (hk : k < 525)
    (hm : m1 = leafM f z m i j k) :
    MemFrame m m1 (localLeaf f z.sp) ∧
      m1.readLE (z.sp-8) 8 = f.leaf ∧ m1.readLE (z.sp+40) 8 = k ∧
      m1.readLE (z.sp+f.idx) 8 = i ∧
      adrs m1 (z.sp+f.aa) = {z.address with word2:=0,word3:=j} := by
  have l := c.path.layout
  have := c.idx
  have := l.low
  have := l.leafPc
  have := e.lo
  have := e.tree
  have := e.layer
  have := e.kp
  rw [hm]
  unfold leafM
  refine ⟨?_,?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [localLeaf] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    try unfold adrs
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals repeat' rw [Nat.mod_eq_of_lt (by omega)]
    all_goals rfl

def NodePre (f : F) (z : Args) (s : State) (i j : Nat) : Prop :=
  s.regs 15 = BitVec.ofNat 64 j ∧ Core f z s ∧ s.mem.readLE (z.sp+f.idx) 8 = i ∧
  s.mem.readLE (z.sp+40) 8 = offset i z.a

def leafVal (f : F) (p : Spec.Params) (z : Args) (m : Memory) (i j : Nat) :=
  Spec.F p (outBytes m z.seed f.n) {z.address with word2:=0,word3:=j}
    (outBytes m (z.sig+offset i z.a*f.n) f.n)

end Forest
end HarnessX86.Process
