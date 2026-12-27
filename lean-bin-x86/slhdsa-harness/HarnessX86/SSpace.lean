import HarnessX86.SProgram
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
variable {q : Input}

structure Space (v : S) (sp : Nat) (m : Memory) : Prop where
  lo : bssEnd+4096 ≤ sp
  hi : sp+v.save ≤ 2^47
  al : sp%16=0
  stack : m.accessible (sp-4096) (4096+v.save) true
  tables : Tables m

theorem Space.wr (e : Space v sp m) (l : sp-4096 ≤ x) (h : x+y ≤ sp+v.save) :
    m.accessible x y true :=
  accessible_mono _ e.stack l (by omega)
theorem Space.rd (e : Space v sp m) (l : sp-4096 ≤ x) (h : x+y ≤ sp+v.save) :
    m.accessible x y false := accessible_read_of_write _ (e.wr l h)
theorem Space.pass (e : Space v sp m) (f : MemFrame m m1 rs)
    (r : m1.regions=m.regions) (ro : Outside 0x200000 0x27db0 rs) : Space v sp m1 :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack,e.tables.frame f r ro⟩

structure Digest (q : Input) (p : Spec.Params) (m : Memory) (off : Nat) : Prop where
  bot : Arena.base ≤ q.md
  top : q.md+p.mdBytes ≤ Arena.base+off
  tree : q.tree<2^64
  kp : q.kp<2^32
  value : outBytes m q.md p.mdBytes=q.msg

theorem Digest.pass (e : Digest q p m origin) (f : MemFrame m m1 rs) (lim : origin ≤ off)
    (ro : Outside q.md p.mdBytes rs) : Digest q p m1 off :=
  ⟨e.bot,Nat.le_trans e.top (Nat.add_le_add_left lim _),e.tree,e.kp,(bytes_frame f _ _ ro).trans e.value⟩

def Input.recover (q : Input) (v : S) (p : Spec.Params) (ptr : Nat) : Forest.Args :=
  ⟨q.sp-32-v.v.f.frame,q.sp+v.root,p.a,p.k,ptr,p.forsSigBytes,q.md,p.mdBytes,
    q.sp+v.pk,q.sp+v.ad,0,q.tree,q.kp⟩

structure Locals (v : S) (q : Input) (p : Spec.Params) (m : Memory) : Prop where
  data : Book v (q.args p 0 0) m
  par : m.readLE (q.sp+v.par) 8=q.par
  out : m.readLE (q.sp+v.out) 8=q.out
  kp : m.readLE (q.sp+v.kp) 8=q.kp
  len : m.readLE (q.sp+v.len) 8=p.mdBytes
  point : Forest.Point (q.recover v p 0) m

structure Gaps (v : S) : Prop where
  stable : ∀ sp origin, bssEnd+4096 ≤ sp →
    Outside (sp+v.par) 8 (full v sp origin) ∧ Outside (sp+v.out) 8 (full v sp origin) ∧
    Outside (sp+v.kp) 8 (full v sp origin) ∧ Outside (sp+v.len) 8 (full v sp origin) ∧
    Outside (sp+v.ad) 20 (full v sp origin)
  saved : ∀ sp, Outside (sp+v.ad) 20 [(sp-40,sp),(sp+v.fptr,sp+v.fptr+8)] ∧
    Outside (sp+v.pk) v.n [(sp-40,sp),(sp+v.fptr,sp+v.fptr+8)]

macro "sf_gaps" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  constructor <;> intros <;> simp [full,area,localArea,S.vec,S.dest,S.tmp,S.fptr] <;> omega))

theorem gaps16 : Gaps s16 := by sf_gaps
theorem gaps24 : Gaps s24 := by sf_gaps
theorem gaps32 : Gaps s32 := by sf_gaps

theorem Locals.pass (e : Locals v q p m) (g : Gaps v) (safe : Safe v) (lo : bssEnd+4096 ≤ q.sp)
    (f : MemFrame m m1 (full v q.sp origin)) : Locals v q p m1 := by
  obtain ⟨a,b,c,d,w⟩ := g.stable q.sp origin lo
  exact ⟨e.data.pass f (safe _ _ lo),(f.readLE _ _ a).trans e.par,(f.readLE _ _ b).trans e.out,
    (f.readLE _ _ c).trans e.kp,(f.readLE _ _ d).trans e.len,e.point.pass f w⟩

theorem Locals.book (e : Locals v q p m) : Book v (q.args p dp off) m :=
  ⟨e.data.sk,e.data.pk,e.data.t,e.data.kind,e.data.kp,e.data.k,e.data.a,e.data.a4,e.data.md⟩

end SignF
end HarnessX86.Process
