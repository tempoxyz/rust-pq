import HarnessX86.BConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

def Select (q : Site) : Prop :=
  ∀ (s : State) (z : Args) (i j b x p : Nat), s.rip = BitVec.ofNat 64 q.head → Head q z s i j b x p →
    Spill q z s.mem → z.sp+q.extent ≤ 2^47 → s.mem.accessible z.sp q.extent true →
    z.a ≤ 14 → b < 8 → z.len < 2^47 → (b < z.a → j < z.len) →
    ReachesRet image (BitVec.ofNat 64 (if b < z.a then q.read else q.take)) s fun t =>
      (if b < z.a then Reading q z t i j b x p else Full q z t i j b x p) ∧ t.mem = s.mem

def Get (q : Site) : Prop :=
  ∀ (s : State) (z : Args) (i j b x p : Nat), s.rip = BitVec.ofNat 64 q.read →
    Reading q z s i j b x p → b < z.a → z.a ≤ 14 → j < z.len → z.md+z.len ≤ 2^47 →
    s.mem.accessible (z.md+j) 1 false →
    let v := Digits.carry x (s.mem.bytes (z.md+j))
    ReachesRet image (BitVec.ofNat 64 (if b+8 < z.a then q.read else q.take)) s fun t =>
      (if b+8 < z.a then Reading q z t i (j+1) (b+8) v p else Full q z t i (j+1) (b+8) v p) ∧ t.mem = s.mem

macro "b_select " q:term " at " rd:num out:num : tactic => `(tactic| (
  rintro s z i j b x p pc ⟨⟨⟨h4,hi,hj,hb,hx,hs⟩,hp,hm,hr,hl,hk⟩,ha⟩ ⟨sa,_,sr,sl,_⟩ top hw aa bb len more
  simp [$q:term,slot] at hi hj hb hx hs hm hr hl hk ha sa sr sl top hw ⊢
  janus64_run until [$rd,$out]
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    try have jb : j < z.len := more (by omega)
    first
    | refine ⟨⟨⟨⟨⟨h4,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩,rfl⟩
    | refine ⟨⟨⟨⟨h4,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,rfl⟩
    all_goals simp [setRegF,h4,hi,hj,hb,hx,hs,hp,hm,hr,hl,hk,ha]
    all_goals try (split <;> first | rfl | omega)
    all_goals intros <;> first | omega | bv_omega))

macro "b_get " q:term " at " rd:num out:num bad:num : tactic => `(tactic| (
  rintro s z i j b x p pc ⟨⟨⟨⟨h4,hi,hj,hb,hx,hs⟩,hp,hm,hr,hl,hk⟩,ha⟩,h1,src⟩ bl al jl hi' hw v
  simp [$q:term] at hi hj hb hx hs hm hr hl hk ha src ⊢
  janus64_run until [$rd,$out,$bad]
  all_goals try contradiction
  all_goals
    split <;> first | apply ReachesRet.done rfl | bv_omega
    first
    | refine ⟨⟨⟨⟨⟨h4,?_,?_,?_,Digits.carry_ok s.mem (z.md+j) x,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,?_,?_⟩,rfl⟩
    | refine ⟨⟨⟨⟨h4,?_,?_,?_,Digits.carry_ok s.mem (z.md+j) x,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,rfl⟩
    all_goals simp [setRegF,h4,hi,hj,hb,hx,hs,hp,hm,hr,hl,hk,ha,h1,src]
    all_goals try bv_omega
))

theorem selectRec16 : Select rec16 := by b_select rec16 at 0x21b070 0x21b030
theorem selectRec24 : Select rec24 := by b_select rec24 at 0x21e600 0x21e5b0
theorem selectRec32 : Select rec32 := by b_select rec32 at 0x221f30 0x221ef0
theorem getRec16 : Get rec16 := by b_get rec16 at 0x21b070 0x21b030 0x21ba2f
theorem getRec24 : Get rec24 := by b_get rec24 at 0x21e600 0x21e5b0 0x21f183
theorem getRec32 : Get rec32 := by b_get rec32 at 0x221f30 0x221ef0 0x222a50

end BaseB
end HarnessX86.Process
