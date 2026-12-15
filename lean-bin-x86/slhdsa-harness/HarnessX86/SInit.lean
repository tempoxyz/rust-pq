import HarnessX86.SEmpty
import HarnessX86.VDecode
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

def Protected (v : S) (sp : Nat) (rs : List (Nat × Nat)) :=
  Outside (sp+v.sk) v.n rs ∧ Outside (sp+v.pk) v.n rs ∧ Outside (sp+v.ad2) 20 rs ∧
  Outside (sp+v.k) 8 rs ∧ Outside (sp+v.a) 8 rs ∧ Outside (sp+v.a4) 4 rs ∧ Outside (sp+v.md) 8 rs

def Safe (v : S) : Prop :=
  ∀ sp origin, bssEnd+4096 ≤ sp → Protected v sp (full v sp origin)

macro "sf_safe" : tactic => `(tactic| (
  intro sp origin lo
  have := Append.consts.2.2.1
  simp [Protected,full,area,localArea,S.vec,S.dest,S.tmp];omega))

theorem Book.pass (e : Book v z m) (b : MemFrame m m1 rs) (h : Protected v z.sp rs) :
    Book v z m1 := by
  obtain ⟨sk,pk,a,k,w,d,md⟩ := h
  exact ⟨(bytes_frame b _ _ sk).trans e.sk,(bytes_frame b _ _ pk).trans e.pk,
    (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans e.t,
    (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans e.kind,
    (b.readLE _ _ (a.of_sub (by omega) (by omega))).trans e.kp,
    (b.readLE _ _ k).trans e.k,(b.readLE _ _ w).trans e.a,
    (b.readLE _ _ d).trans e.a4,(b.readLE _ _ md).trans e.md⟩

def topArea (v : S) (sp : Nat) :=
  [(sp+v.dp,sp+v.dp+8),(sp+v.tree,sp+v.tree+8),(sp+v.leaf,sp+v.leaf+4),
   (sp+v.zero,sp+v.zero+4),(sp+v.vec,sp+v.vec+24)]

def Fresh (v : S) : Prop :=
  ∀ (z : Args) (m : Memory), z.ptr < 2^47 → z.kp < 2^32 → z.tree < 2^64 →
  let u := header v z m
  u.readLE (z.sp+v.dp) 8 = z.ptr ∧ u.readLE (z.sp+v.tree) 8 = z.tree ∧
  u.readLE (z.sp+v.leaf) 4 = z.kp ∧ u.readLE (z.sp+v.zero) 4 = 0 ∧
  u.readLE (z.sp+v.vec) 8 = 0 ∧ u.readLE (z.sp+v.vec+8) 8 = 1 ∧ u.readLE (z.sp+v.vec+16) 8 = 0

macro "sf_fresh" : tactic => `(tactic| (
  intro z m bp bk bt
  simp only [header,S.vec,Nat.add_assoc,Nat.reduceAdd]
  repeat' apply And.intro
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem safe16 : Safe s16 := by sf_safe
theorem fresh16 : Fresh s16 := by sf_fresh
theorem safe24 : Safe s24 := by sf_safe
theorem fresh24 : Fresh s24 := by sf_fresh
theorem safe32 : Safe s32 := by sf_safe
theorem fresh32 : Fresh s32 := by sf_fresh

theorem init (start : Start v) (safe : Safe v) (fresh : Fresh v) (e : Ready v z s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.b.done) (h4 : s.regs 4 = BitVec.ofNat 64 z.sp)
    (h15 : s.regs 15 = BitVec.ofNat 64 z.tree) (hw : v.n≠16 → s.regs 13 = BitVec.ofNat 64 z.a)
    (ptr : s.mem.readLE (z.sp+v.tmp+8) 8 = z.ptr) (pool : Pool s.mem z.origin) :
    ReachesRet image (BitVec.ofNat 64 v.row) s fun t =>
      MemFrame s.mem t.mem (full v z.sp z.origin) ∧ Env v z t.mem ∧
      Buffer v z t.mem 1 0 z.origin [] ∧ Row v z t 0 1 0 := by
  have lo := e.lo
  obtain ⟨az,al⟩ := e.a
  obtain ⟨base,_,top,lim⟩ := Append.consts
  have p := e.below
  have b := e.bound
  have kp := e.kp
  have tr := e.tree
  have bt : z.ptr < 2^47 := by omega
  have ly : s.mem.readLE (z.sp+v.ad2+8) 4 = 0 := by
    have h := e.book.kind
    rw [readLE_add _ _ 4 4] at h
    have := readLE_lt s.mem (z.sp+v.ad2+8) 4
    omega
  refine (start z s pc h4 h15 hw az al bt kp tr e.hi (e.wr (by omega) (by omega)) ptr
    e.book.t ly e.book.kp (Verify.lowWord e.book.a (by omega))).mono ?_
  rintro t ⟨row,mt⟩
  have ft : MemFrame s.mem t.mem (topArea v z.sp) := by
    rw [mt];unfold header
    repeat apply memFrame_write_in _ _ _ _ (by simp [topArea];intros;omega)
    exact MemFrame.refl _ _
  have ff : MemFrame s.mem t.mem (full v z.sp z.origin) :=
    ft.mono (by simp [full,area,topArea,localArea];intros;omega)
  have rt : t.mem.regions = s.mem.regions := by rw [mt];rfl
  have := e.len
  obtain ⟨dp,tree,leaf,zero,c0,p1,l0⟩ := fresh z s.mem bt kp tr
  refine ⟨ff,⟨⟨lo,e.hi,e.al,e.a,e.k,(ft.accessible _ _ _).trans e.stack,
    e.tables.frame ft rt (by have : 0x200000+0x27db0≤Arena.base := (by decide);simp [topArea];omega),
    e.book.pass ff (safe _ _ lo),e.values.pass ft (by simp [topArea];omega),e.len,e.small,p,b,
    (ft.accessible _ _ _).trans e.read,tr,kp⟩,?_,?_,?_,?_⟩,
    Append.Held.empty (pool.pass ft (by simp [topArea];omega) (by simp [topArea];omega)) ?_ ?_ ?_,row⟩
  · rw [mt];exact dp
  · rw [mt];exact tree
  · rw [mt];exact leaf
  · rw [mt];exact zero
  · rw [mt];exact c0
  · rw [mt];exact p1
  · rw [mt];exact l0

end SignF
end HarnessX86.Process
