import HarnessX86.FBefore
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

structure Point (z : Args) (m : Memory) : Prop where
  tree : m.readLE z.ad 8 = z.tree
  layer : m.readLE (z.ad+8) 4 = z.layer
  typ : m.readLE (z.ad+12) 4 = 3
  kp : m.readLE (z.ad+16) 4 = z.kp

theorem Point.pass (h : Point z m) (b : MemFrame m m1 rs) (r : Outside z.ad 20 rs) : Point z m1 :=
  ⟨(b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.tree,
    (b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.layer,
    (b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.typ,
    (b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.kp⟩

theorem Caller.pass (h : Caller f z m) (b : MemFrame m m1 rs) (r : Outside (z.sp+f.frame) 24 rs) :
    Caller f z m1 :=
  ⟨(b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.bytes,
    (b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.seed,
    (b.readLE _ _ (r.of_sub (by omega) (by omega))).trans h.addr⟩

def stack (f : F) (sp off : Nat) :=
  [(sp-1024,sp+f.frame-8),(Arena.base+off,cursor+8)]

def changed (f : F) (sp d off : Nat) := (d,d+f.n) :: stack f sp off

structure Inputs (f : F) (z : Args) (m : Memory) (off : Nat) : Prop where
  space : Space f z m
  pool : Pool m off
  budget : off+3072 ≤ limit
  dst : z.sp+f.frame+24 ≤ z.d
  high : z.d+f.n ≤ 2^47
  write : m.accessible z.d f.n true
  addr : z.sp+f.frame+24 ≤ z.ad
  addrTop : z.ad+20 ≤ 2^47
  addrRead : m.accessible z.ad 20 false
  point : Point z m
  sig : z.sig+z.len ≤ Arena.base+off ∨ cursor+8 ≤ z.sig
  seed : z.seed+f.n ≤ Arena.base+off ∨ cursor+8 ≤ z.seed
  digest : z.md+z.bytes ≤ Arena.base+off ∨ cursor+8 ≤ z.md ∧ z.md+z.bytes ≤ z.sp-1024 ∨
    z.sp+f.frame+24 ≤ z.md
  bits : z.k*z.a ≤ 8*z.bytes
  bytes : z.bytes ≤ 64
  highMD : z.md+z.bytes ≤ 2^47
  read : m.accessible z.md z.bytes false
  len : z.len < 2^47

theorem Inputs.seedOut (e : Inputs f z m off) : Outside z.seed f.n (stack f z.sp off) := by
  have := e.space.seedAway;have := e.seed
  simp [stack];omega

theorem Inputs.sigOut (e : Inputs f z m off) : Outside z.sig z.len (stack f z.sp off) := by
  have := e.space.sigAway;have := e.sig
  simp [stack];omega

theorem Space.stackPass (e : Space f z m) (b : MemFrame m m1 (Forest.stack f z.sp off))
    (r : m1.regions = m.regions) : Space f z m1 := by
  have a : 0x200000+0x27db0 ≤ Arena.base ∧ Arena.base ≤ bssEnd := by decide
  have := e.lo
  exact e.pass b r (by simp [Forest.stack];omega)

def freed (f : F) (sp off : Nat) := [(sp-120,sp),(sp+f.aa,sp+f.aa+24),(Arena.base+off,cursor+8)]

theorem Meta.pass (h : Meta f z m) (g : Layout f) (pl : Places f)
    (lo : bssEnd+1024 ≤ z.sp) (b : MemFrame m m1 (freed f z.sp off)) : Meta f z m1 := by
  have := BaseB.bot.2.2
  have := g.low
  obtain ⟨d,_,s,l,k,_⟩ := pl.table z.sp
  have narrow : ∀ a, Outside (z.sp+a) 8 (rowAreas f z.sp) → m1.readLE (z.sp+a) 8 = m.readLE (z.sp+a) 8 := by
    intro a ha
    have o := ha.2.2.2.2.2.2.2.2.2.1
    exact b.readLE _ _ (by simp [freed];omega)
  exact ⟨(narrow _ d).trans h.dst,(narrow _ s).trans h.sig,(narrow _ l).trans h.len,(narrow _ k).trans h.num,
    (b.readLE _ _ (by simp [freed];omega)).trans h.small,(b.readLE _ _ (by simp [freed];omega)).trans h.a⟩

structure Data (f : F) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) : Prop where
  vals : Values m ptr ds
  len : ds.length = z.k
  small : ∀ x ∈ ds, x < 2^z.a
  below : ptr+4*z.k ≤ cursor
  rd : m.accessible ptr (4*z.k) false

theorem Data.pass (d : Data f z m ptr ds) (lo : bssEnd+1024 ≤ z.sp) (b : MemFrame m m1 (work f z.sp)) :
    Data f z m1 ptr ds := by
  have := BaseB.bot.2.2
  have := d.below
  have := d.len
  exact ⟨d.vals.pass b (by simp [work];omega),d.len,d.small,d.below,(b.accessible _ _ _).trans d.rd⟩

end Forest
end HarnessX86.Process
