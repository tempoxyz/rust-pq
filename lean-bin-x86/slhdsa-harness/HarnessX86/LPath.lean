import HarnessX86.LSaved
import HarnessX86.RPath
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

def Shape.wide (r : Shape) := if r.n=16 then 16 else 64

def trail (r : Shape) (z : Args) :=
  [(z.sp-3880,z.sp),(z.sp+r.node,z.sp+r.node+r.n),
    (z.sp+r.adr,z.sp+r.adr+r.wide),(z.sp+r.buf,z.sp+r.buf+128)]

def node (r : Shape) (sp : Nat) (s : State) :=
  if r.n=16 then outBytes s.mem (sp+r.node) 16 else
    let low := leBytes (s.regs 1).toNat 8 ++ leBytes (s.regs 0).toNat 8 ++ leBytes (s.regs 2).toNat 8
    if r.n=24 then low else low ++ leBytes (s.regs 6).toNat 8

theorem node_size (h : Real r) : (node r sp s).length=r.n := by
  rcases h with rfl|rfl|rfl <;>
    simp [node,l16,l24,l32,Shape.n,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,
      Portable.b16,Portable.b24,Portable.b32,out_len,leBytes]

def parent (z : Args) (j x : Nat) : Spec.Adrs := ⟨z.layer,z.tree,2,0,j+1,x⟩
def auth (r : Shape) (z : Args) (m : Memory) :=
  outBytes m (z.sig+r.l*r.n) (z.hp*r.n)
def sibling (r : Shape) (z : Args) (i : Nat) := z.sig+r.l*r.n+i*r.n
def other (r : Shape) (z : Args) (m : Memory) (i : Nat) := outBytes m (sibling r z i) r.n
def pair (idx : Nat) (xs ys : Bytes) := if idx%2=0 then xs++ys else ys++xs

def pathRegs (r : Shape) (z : Args) (s : State) (i idx : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs r.kr=BitVec.ofNat 64 idx ∧
  s.regs r.sr=BitVec.ofNat 64 (z.sig+r.l*r.n+(if r.n=16 then i*r.n else 0)) ∧
  s.regs (if r.n=32 then 13 else 14)=BitVec.ofNat 64 (if r.n=16 then i else i*r.n) ∧
  s.regs (if r.n=32 then 3 else 12)=BitVec.ofNat 64 (if r.n=16 then z.hp else i+1) ∧
  s.regs (if r.n=32 then 12 else 13)=BitVec.ofNat 64
    (if r.n=16 then z.hp else z.sp+(if r.n=24 then 223 else 255))

def pathBook (r : Shape) (z : Args) (m : Memory) :=
  m.readLE (z.sp+r.dst) 8=z.d ∧
  (r.n≠16 → m.readLE (z.sp+(if r.n=24 then 16 else 32)) 8=revBytesNat 8 z.tree ∧
    m.readLE (z.sp+(if r.n=24 then 8 else 16)) 8=z.hp*r.n ∧
    m.readLE (z.sp+(if r.n=24 then 32 else 24)) 8=(if r.n=24 then r.sigLen z else z.hp*r.n))

theorem pathBook.pass (h : Real r) (b : pathBook r z m) (f : MemFrame m m1 (trail r z)) :
    pathBook r z m1 := by
  refine ⟨(f.readLE _ _ ?_).trans b.1,fun nz =>
    ⟨(f.readLE _ _ ?_).trans (b.2 nz).1,(f.readLE _ _ ?_).trans (b.2 nz).2.1,
      (f.readLE _ _ ?_).trans (b.2 nz).2.2⟩⟩
  all_goals rcases h with rfl|rfl|rfl
  all_goals try (exfalso;apply_assumption <;> rfl)
  all_goals simp [trail,Shape.wide,Shape.buf,l16,l24,l32,Shape.n,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,
      Portable.b16,Portable.b24,Portable.b32] <;> omega

theorem trailFits (h : Real r) (f : MemFrame m m1 (trail r z)) : MemFrame m m1 (work r z) := by
  apply f.mono
  rcases h with rfl|rfl|rfl <;>
    simp [trail,Shape.wide,Shape.buf,work,Shape.slot,l16,l24,l32,Shape.n,Keys.Variant.n,
      Keys.q16,Keys.q24,Keys.q32,Portable.b16,Portable.b24,Portable.b32] <;> intros <;> omega

theorem slice (e : Env r z m pk) (hi : i<z.hp) :
    sibling r z i+r.n≤2^47 ∧
    (sibling r z i+r.n≤z.sp-3880 ∨ z.sp+r.frame+20≤sibling r z i) ∧
    m.accessible (sibling r z i) r.n false := by
  have ne := e.sigAway
  have sh := e.sigTop
  have w := Nat.mul_le_mul_right r.n (show i+1≤z.hp from hi)
  rw [Nat.succ_mul] at w
  simp only [Shape.sigLen,Nat.add_mul] at ne sh
  refine ⟨?_,?_,accessible_mono _ e.sigRd ?_ ?_⟩ <;> simp only [sibling,Shape.sigLen,Nat.add_mul] <;> omega

theorem auth_eq (hp : Params p r) (hi : i<z.hp) :
    Spec.block p (auth r z m) i=other r z m i := by
  have n : p.n=r.n := hp.n
  have w := Nat.mul_le_mul_right r.n (show i+1≤z.hp from hi)
  rw [Nat.succ_mul] at w
  rw [Spec.block,n,auth,← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega)]
  rfl

end Sha.Recover
end HarnessX86.Process
