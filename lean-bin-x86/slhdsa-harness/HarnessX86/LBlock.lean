import HarnessX86.LStore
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

/-- The unrolled verification loop interleaves the payload moves and
    header writes. Move only disjoint stores, preserving their sources. -/
theorem commute {v : Nat} (hn : n=24 ∨ n=32) (ne : a+k≤d ∨ d+n+n≤a) :
    putBoth n s (m.writeLE a k v) d b idx=(putBoth n s m d b idx).writeLE a k v := by
  rcases hn with rfl|rfl <;> unfold putBoth <;> split <;>
    simp only [putNode,putSibling,Nat.reduceEqDiff,ite_true,ite_false] <;>
    repeat' rw [Janus.Arm64.Memory.writeLE_comm (b:=a) (k:=k) _ _ _ (by omega)]

def assembled (r : Shape) (s : State) (z : Args) (i idx : Nat) :=
  Digest.D64.final ((parent z i (idx/2)).compress ++ pair idx (node r z.sp s) (other r z s.mem i))

def shadow (z : Args) (k : Nat) : X.Args := ⟨z.sp+k,0,0,z.seed,z.layer,z.tree⟩

def prepared24 (s : State) (z : Args) (i idx : Nat) :=
  let y := shadow z 128
  let m := Tree.parentBytes (Tree.zero24 s.mem y.sp) y (idx/2) i
  let m := putBoth 24 s m (y.sp+46) (sibling l24 z i) idx
  let m := m.writeLE (y.sp+94) 1 128
  m.writeLE (y.sp+150) 2 0x3006

theorem prepared24_ok (s : State) (z : Args) (i idx : Nat) :
    MemFrame s.mem (prepared24 s z i idx) [(z.sp+152,z.sp+280)] ∧
    outBytes (prepared24 s z i idx) (z.sp+152) 128=assembled l24 s z i idx := by
  let y := shadow z 128
  let val := putBoth 24 s s.mem (y.sp+46) (sibling l24 z i) idx
  have same : prepared24 s z i idx=Tree.parent24 val y (idx/2) i := by
    simp (disch:=omega) only [prepared24,Tree.parent24,Tree.parentBytes,Tree.zero24,y,val,shadow,
      commute (n:=24) (by decide)]
  obtain ⟨f,t⟩ := putBoth_out (r:=l24) (by decide) s s.mem (y.sp+46) (sibling l24 z i) z.sp idx
  obtain ⟨g,d⟩ := Tree.construct24 val y (idx/2) i
  rw [same]
  constructor
  · exact f.trans g (by simp [y,shadow,l24,Shape.n,Keys.Variant.n,Keys.q24,Portable.b24];intros;omega)
  change outBytes (Tree.parent24 val y (idx/2) i) (y.sp+24) 128=_
  rw [d,Tree.group]
  have pairEq : outBytes val (y.sp+46) 24 ++ outBytes val (y.sp+70) 24 =
      pair idx (node l24 z.sp s) (other l24 z s.mem i) := by
    change outBytes val (y.sp+46) 24 ++ outBytes val (y.sp+46+24) 24=_
    rw [← out_join];exact t
  rw [pairEq];rfl

def prepared32 (s : State) (z : Args) (i idx : Nat) :=
  let y := shadow z 144
  let m := Tree.parentBytes (Tree.zero32 s.mem y.sp) y (idx/2) i
  let m := putBoth 32 s m (y.sp+46) (sibling l32 z i) idx
  let m := m.writeLE (y.sp+110) 1 128
  m.writeLE (y.sp+150) 2 0xb006

theorem prepared32_ok (s : State) (z : Args) (i idx : Nat) :
    MemFrame s.mem (prepared32 s z i idx) [(z.sp+168,z.sp+296)] ∧
    outBytes (prepared32 s z i idx) (z.sp+168) 128=assembled l32 s z i idx := by
  let y := shadow z 144
  let val := putBoth 32 s s.mem (y.sp+46) (sibling l32 z i) idx
  have same : prepared32 s z i idx=Tree.parent32 val y (idx/2) i := by
    simp (disch:=omega) only [prepared32,Tree.parent32,Tree.parentBytes,Tree.zero32,y,val,shadow,
      commute (n:=32) (by decide)]
  obtain ⟨f,t⟩ := putBoth_out (r:=l32) (by decide) s s.mem (y.sp+46) (sibling l32 z i) z.sp idx
  obtain ⟨g,d⟩ := Tree.construct32 val y (idx/2) i
  rw [same]
  constructor
  · exact f.trans g (by simp [y,shadow,l32,Shape.n,Keys.Variant.n,Keys.q32,Portable.b32];intros;omega)
  change outBytes (Tree.parent32 val y (idx/2) i) (y.sp+24) 128=_
  rw [d,Tree.group]
  have pairEq : outBytes val (y.sp+46) 32 ++ outBytes val (y.sp+78) 32 =
      pair idx (node l32 z.sp s) (other l32 z s.mem i) := by
    change outBytes val (y.sp+46) 32 ++ outBytes val (y.sp+46+32) 32=_
    rw [← out_join];exact t
  rw [pairEq];rfl


end Sha.Recover
end HarnessX86.Process
