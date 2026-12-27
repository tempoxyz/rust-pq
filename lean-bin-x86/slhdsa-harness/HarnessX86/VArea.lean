import HarnessX86.VConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

/-- The caller owns the whole verifier frame and 2 KiB of scratch below
it. The input is above the arena and below every stack allocation. -/
structure Area (v : V) (sp : Nat) (m : Memory) : Prop where
  lo : bssEnd+2048 ≤ sp
  hi : sp+v.frame ≤ 2^47
  al : sp%16 = 0
  stack : m.accessible (sp-2048) (2048+v.frame) true
  input : m.accessible inputBase inputSize false
  const : Tables m

theorem Area.wr (e : Area v sp m) (b : sp-2048 ≤ a) (h : a+n ≤ sp+v.frame) :
    m.accessible a n true := accessible_mono _ e.stack b (by have := e.lo;omega)

theorem Area.rd (e : Area v sp m) (b : inputBase ≤ a) (h : a+n ≤ bssEnd) :
    m.accessible a n false := accessible_mono _ e.input b h

theorem Area.pass (e : Area v sp m) (f : MemFrame m m1 rs) (r : m1.regions = m.regions)
    (h : Outside 0x200000 0x27db0 rs) : Area v sp m1 :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.input,
    e.const.frame f r h⟩

def paths (v : V) (sp : Nat) :=
  [(sp-2048,sp),(Arena.base,cursor+8),(sp+v.node,sp+v.node+v.n),(sp+v.tmp,sp+v.tmp+v.n)]

def internal (v : V) (sp : Nat) :=
  [(sp-2048,sp+v.save),(Arena.base,cursor+8)]

theorem bot : 0x200000+0x27db0 ≤ Arena.base ∧ Arena.base ≤ cursor ∧ cursor+8 = inputBase ∧
    inputBase ≤ bssEnd ∧ bssEnd < 2^47 := by decide

theorem Area.paths (e : Area v sp m) (f : MemFrame m m1 (Verify.paths v sp))
    (r : m1.regions = m.regions) : Area v sp m1 := by
  obtain ⟨a,b,c,d,_⟩ := bot
  have := e.lo
  exact e.pass f r (by simp [Verify.paths];omega)

theorem Area.internal (e : Area v sp m) (f : MemFrame m m1 (Verify.internal v sp))
    (r : m1.regions = m.regions) : Area v sp m1 := by
  obtain ⟨a,b,c,d,_⟩ := bot
  have := e.lo
  exact e.pass f r (by simp [Verify.internal];omega)

theorem fromPath (l : Layout v) (f : MemFrame m m1 (paths v sp)) : MemFrame m m1 (internal v sp) := by
  have := l.buf
  exact f.mono (by simp [internal,paths];intros;omega)

theorem Profile.fits (e : Profile v p) (l : Layout v) :
    inputBase ≤ v.ht p ∧ v.ht p + v.total p ≤ bssEnd ∧ v.total p < 2^32 ∧
    inputBase ≤ seed ∧ seed+v.n ≤ bssEnd := by
  have := e.form
  have := e.bound
  have := l.size
  simp only [V.ht,V.fs,V.signature,seed,bssEnd,inputSize];omega

structure Static (v : V) (sp : Nat) (p : Spec.Params) (m : Memory) : Prop where
  hp : m.readLE (sp+v.hp) 8 = p.hp
  d : m.readLE (sp+v.dl) 8 = p.d
  mask : m.readLE (sp+v.mask) 8 = 2^p.hp-1
  shift : m.readLE (sp+v.shift) 8 = p.hp
  span : m.readLE (sp+v.span) 8 = v.total p

def separated (v : V) : Prop :=
  ∀ sp, bssEnd+2048 ≤ sp →
    Outside (sp+v.hp) 8 (paths v sp) ∧ Outside (sp+v.dl) 8 (paths v sp) ∧
    Outside (sp+v.mask) 8 (paths v sp) ∧ Outside (sp+v.shift) 8 (paths v sp) ∧
    Outside (sp+v.span) 8 (paths v sp) ∧ Outside (sp+v.root) v.n (paths v sp)

theorem sep16 : separated v16 := by
  intro sp lo;have h : cursor+8 ≤ bssEnd := by decide
  simp [paths,V.shift] <;> omega
theorem sep24 : separated v24 := by
  intro sp lo;have h : cursor+8 ≤ bssEnd := by decide
  simp [paths,V.shift] <;> omega
theorem sep32 : separated v32 := by
  intro sp lo;have h : cursor+8 ≤ bssEnd := by decide
  simp [paths,V.shift] <;> omega

theorem Static.pass (a : Static v sp p m) (l : separated v) (lo : bssEnd+2048 ≤ sp)
    (f : MemFrame m m1 (paths v sp)) : Static v sp p m1 := by
  obtain ⟨h,d,t,r,q,_⟩ := l sp lo
  exact ⟨(f.readLE _ _ h).trans a.hp,(f.readLE _ _ d).trans a.d,(f.readLE _ _ t).trans a.mask,
    (f.readLE _ _ r).trans a.shift,(f.readLE _ _ q).trans a.span⟩

end Verify
end HarnessX86.Process
