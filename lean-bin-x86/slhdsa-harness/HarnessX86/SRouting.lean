import HarnessX86.SEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def callArea (v : S) (sp : Nat) := [(sp-4096,sp),(sp+v.tmp,sp+v.tmp+32)]
def work (v : S) (sp : Nat) := (sp+v.dest,sp+v.dest+v.n) :: callArea v sp
def steps (v : S) (sp origin : Nat) :=
  (sp+v.vec,sp+v.vec+24) :: (Arena.base+origin,cursor+8) :: work v sp

/-- Register allocation and non-aliasing properties specialized once per
monomorphization. The counter reloads for the 192-bit build use stack slots. -/
structure Routing (v : S) : Prop where
  digit : ∀ sp origin, bssEnd+4096 ≤ sp → Outside (sp+v.digit) 4 (steps v sp origin)
  mark : ∀ sp origin, bssEnd+4096 ≤ sp → v.n=24 → Outside (sp+v.stash) 8 (steps v sp origin)
  disjoint : v.n=24 → v.digit+4 ≤ v.stash ∨ v.stash+8 ≤ v.digit
  lr : v.secret.lr=3 ∧ v.sibling.lr=3
  modes : v.secret.mode=0 ∧ v.secret.aux=0 ∧ v.sibling.mode≠2 ∧ v.sibling.aux=0
  cache : v.n ≠ 16 → (9,v.md) ∈ v.sibling.reload
  keep : ∀ q : Append.Site, q=v.secret ∨ q=v.sibling →
    15 ∈ q.kept ∧ (v.n=24 → 13 ∈ q.kept) ∧ (v.n≠24 → v.hold ∈ q.kept) ∧
    v.jr ∈ q.kept ∧ v.down ∈ q.kept
  regs : ∀ s t, saved s t → t.regs v.secret.pr=s.regs v.secret.pr ∧
    t.regs v.hold=s.regs v.hold ∧ t.regs v.jr=s.regs v.jr ∧ t.regs v.down=s.regs v.down

macro "sf_route" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  constructor
  · intros; simp [steps,work,callArea,S.tmp,S.dest,S.vec];omega
  · intro sp o l n; simp at n <;> simp [steps,work,callArea,S.tmp,S.dest,S.vec] <;> omega
  · decide
  · decide
  · decide
  · intro h;first | decide | contradiction
  · rintro q (h|h) <;> rw [h] <;> decide
  · intro s t k
    simp only [k.r3,k.r5,k.r12,k.r13,k.r14,k.r15,and_self]))

theorem route16 : Routing s16 := by sf_route
theorem route24 : Routing s24 := by sf_route
theorem route32 : Routing s32 := by sf_route
theorem Track.pass (r : Track v z s) (h : saved s t) : Track v z t :=
  ⟨h.r15.trans r.1,fun a => h.r13.trans (r.2 a)⟩
theorem Tag.pass (r : Tag v s i) (b : Routing v) (h : saved s t) : Tag v t i :=
  fun a => (b.regs s t h).2.1.trans (r a)

theorem Regs.pass (r : Regs v z s ptr len) (b : Routing v) (h : saved s t)
    (h4 : t.regs 4=BitVec.ofNat 64 z.sp) : Regs v z t ptr len :=
  ⟨h4,h.r3.trans r.2.1,(b.regs s t h).1.trans r.2.2.1,r.2.2.2.pass h⟩

theorem Counters.pass (r : Counters v z s i j) (b : Routing v) (h : saved s t) :
    Counters v z t i j :=
  ⟨r.1.pass b h,(b.regs s t h).2.2.1.trans r.2.1,(b.regs s t h).2.2.2.trans r.2.2⟩

theorem workLocal (f : MemFrame m m1 (work v sp)) : MemFrame m m1 (localArea v sp) :=
  f.mono (by simp [localArea,work,callArea];intros;omega)

theorem wide (f : MemFrame m m1 (steps v sp origin)) : MemFrame m m1 (area v sp origin) :=
  f.mono (by simp [area,localArea,steps,work,callArea];intros;omega)

end SignF
end HarnessX86.Process
