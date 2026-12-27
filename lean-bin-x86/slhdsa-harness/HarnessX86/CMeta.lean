import HarnessX86.CInitial
import HarnessX86.CBook
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

def initial (r : C) (sp : Nat) :=
  [(sp+r.v.chain.d,sp+r.v.chain.d+24),(sp+r.v.chain.cache,sp+r.v.chain.cache+8),
   (sp+r.total,sp+r.total+8),(sp+r.layer,sp+r.layer+8),(sp+r.leaf,sp+r.leaf+8),
   (sp+r.tab,sp+r.tab+8),(sp+r.ld,sp+r.ld+4),(sp+r.tr,sp+r.tr+8),(sp+r.kp,sp+r.kp+4)]

def allRows (r : C) (sp origin : Nat) :=
  (sp+r.total,sp+r.total+8) :: (sp+r.layer,sp+r.layer+8) :: (sp+r.leaf,sp+r.leaf+8) ::
  (sp+r.tab,sp+r.tab+8) :: (sp+r.ld,sp+r.ld+4) :: (sp+r.tr,sp+r.tr+8) ::
  (sp+r.kp,sp+r.kp+4) :: area r sp origin

theorem initialFrame (eq : m1=openM r z m dp) : MemFrame m m1 (initial r z.sp) := by
  rw [eq];unfold openM
  split
  all_goals
    repeat apply memFrame_write_in _ _ _ _ (by simp [initial] <;> intros <;> omega)
    exact MemFrame.refl _ _

def Facts (r : C) : Prop :=
  ∀ (z : Args) (dp : Nat) (m : Memory), dp<2^47 → z.tree<2^64 → z.layer<2^32 → z.kp<2^32 →
    (r.n=32 → m.readLE (z.sp+r.leaf) 8=z.kp) →
    let t := openM r z m dp
    t.readLE (z.sp+r.ld) 4=revBytesNat 4 z.layer ∧
    t.readLE (z.sp+r.tr) 8=revBytesNat 8 z.tree ∧
    t.readLE (z.sp+r.kp) 4=revBytesNat 4 z.kp ∧ t.readLE (z.sp+r.tab) 8=dp ∧
    t.readLE (z.sp+r.total) 8=r.wlen ∧ t.readLE (z.sp+r.layer) 8=z.layer ∧
    t.readLE (z.sp+r.leaf) 8=z.kp ∧ t.readLE (z.sp+r.v.chain.cache) 8=1 ∧
    t.readLE (z.sp+r.v.chain.d) 8=0 ∧ t.readLE (z.sp+r.v.chain.d+8) 8=1 ∧
    t.readLE (z.sp+r.v.chain.d+16) 8=0

macro "sc_read " v:term " with " h:term " using " a:term : tactic => `(tactic| (
  intro z dp m hp ht hl hk u
  have lb : revBytesNat 4 z.layer < 2^32 := rev_bound _ _
  have kb : revBytesNat 4 z.kp < 2^32 := rev_bound _ _
  have tb : revBytesNat 8 z.tree < 2^64 := rev_bound _ _
  simp [openM,C.wlen,$v:term,$h:term,$a:term,Nat.add_assoc] at u ⊢
  repeat' apply And.intro
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem facts16 : Facts c16 := by sc_read c16 with SignF.s16 using Append.chain16
theorem facts24 : Facts c24 := by sc_read c24 with SignF.s24 using Append.chain24
theorem facts32 : Facts c32 := by sc_read c32 with SignF.s32 using Append.chain32

structure Init (r : C) : Prop where
  start : Start r
  facts : Facts r
  keys : ∀ sp, Outside (sp+r.v.sk) r.n (initial r sp) ∧ Outside (sp+r.v.pk) r.n (initial r sp)

theorem initChain16 : Init c16 :=
  ⟨start16,facts16,by intro sp;simp [initial] <;> omega⟩
theorem initChain24 : Init c24 :=
  ⟨start24,facts24,by intro sp;simp [initial] <;> omega⟩
theorem initChain32 : Init c32 :=
  ⟨start32,facts32,by intro sp;simp [initial] <;> omega⟩

end SignChain
end HarnessX86.Process
