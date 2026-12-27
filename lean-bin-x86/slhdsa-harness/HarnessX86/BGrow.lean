import HarnessX86.BPost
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

macro "b_grow " q:term : tactic => `(tactic| (
  intro s sp pc h4 lo top hw
  simp [$q:term] at pc ⊢
  janus64_run until [0x208990]
  all_goals simp [saved,setRegF] <;> bv_omega))

macro "b_resume " q:term " to " put:num : tactic => `(tactic| (
  rintro s t z i j b x p y f pc ⟨⟨⟨_,hi,hj,hb,hx,hs⟩,_,hm,hr,hl,hk⟩,hy,ha⟩ st h4 ⟨sa,sm,sr,sl,sk⟩ aa top hw pf
  have mb : z.mask < 2^32 := by have := Nat.pow_le_pow_right (by decide : 0<2) aa;unfold Args.mask;omega
  simp [$q:term,slot,Nat.add_assoc] at hi hj hb hx hs hm hr hl hk hy ha sa sm sr sl sk top hw pf ⊢
  janus64_run until [$put]
  refine ⟨⟨⟨h4,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩
  all_goals simp [setRegF,st.r3,st.r5,st.r12,st.r13,st.r14,st.r15,hi,hj,hb,hx,hs,hm,hr,hl,hk,hy,ha]
  all_goals first | exact zext32 mb | exact zext32 (by omega)))
theorem growRec16 : Grow rec16 := by b_grow rec16
theorem growRec24 : Grow rec24 := by b_grow rec24
theorem growRec32 : Grow rec32 := by b_grow rec32
theorem resumeRec16 : Resume rec16 := by b_resume rec16 to 0x21b042
theorem resumeRec24 : Resume rec24 := by b_resume rec24 to 0x21e5c5
theorem resumeRec32 : Resume rec32 := by b_resume rec32 to 0x221f02

end BaseB
end HarnessX86.Process
