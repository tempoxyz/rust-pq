import HarnessX86.FEntry
import HarnessX86.FTable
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

structure Caller (f : F) (z : Args) (m : Memory) : Prop where
  bytes : m.readLE (z.sp+f.frame) 8 = z.bytes
  seed : m.readLE (z.sp+f.frame+8) 8 = z.seed
  addr : m.readLE (z.sp+f.frame+16) 8 = z.ad

structure Meta (f : F) (z : Args) (m : Memory) : Prop where
  dst : m.readLE (z.sp+f.d) 8 = z.d
  sig : m.readLE (z.sp+f.sig) 8 = z.sig
  len : m.readLE (z.sp+f.len) 8 = z.len
  num : m.readLE (z.sp+f.num) 8 = z.k
  small : m.readLE (z.sp+40) 4 = z.k
  a : m.readLE (z.sp+56) 4 = z.a

def Before (f : F) : Prop :=
  ∀ (s : State) (z : Args), In f z s → z.d < 2^47 → z.sig < 2^47 → z.len < 2^47 → z.a ≤ 14 → z.k ≤ 35 →
    let m := enterM f z s
    MemFrame s.mem m [(z.sp,z.sp+f.frame-8)] ∧ slots s m (z.sp+f.acc+208) pushes ∧
    Meta f z m ∧ BaseB.Spill f.b2 z.bits m ∧ m.readLE (z.sp+f.aa) 8 = 0 ∧
    m.readLE (z.sp+f.aa+8) 8 = 4 ∧ m.readLE (z.sp+f.aa+16) 8 = 0

macro "f_before " v:term " with " q:term : tactic => `(tactic| (
  intro s z h d sig len al kl m
  have mb : z.bits.mask < 256^4 := by
    have := Nat.pow_le_pow_right (by decide : 0<2) al
    simp only [BaseB.Args.mask,Args.bits];omega
  have hsize := h.size
  have f0 := spill_frame s (z.sp+($v:term).acc+208) pushes
  have f : MemFrame (spill s (z.sp+($v:term).acc+208) pushes) m [(z.sp,z.sp+400)] := by
    dsimp [m,enterM,$v:term]
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  have fs := f0.trans f (rs'' := [(z.sp,z.sp+($v:term).frame-8)])
    (by simp [pushes,$v:term,F.frame];intros;omega)
  refine ⟨fs,(spill_ok _ _ _).frame f (by simp [pushes,$v:term]),
    ⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  case refine_10 =>
    exact (fs.readLE _ _ (by simp [$v:term,$q:term,Args.bits,F.frame] <;> omega)).trans hsize
  all_goals
    simp [BaseB.slot,m,enterM,$v:term,$q:term,Args.bits] at mb ⊢
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega))

theorem before16 : Before f16 := by f_before f16 with BaseB.rec16
theorem before24 : Before f24 := by f_before f24 with BaseB.rec24
theorem before32 : Before f32 := by f_before f32 with BaseB.rec32

end Forest
end HarnessX86.Process
