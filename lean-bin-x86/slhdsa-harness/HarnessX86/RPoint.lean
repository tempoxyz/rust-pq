import HarnessX86.RStart
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def endpoint (r : R) (z : Args) (m : Memory) (p : Spec.Params) (i j : Nat) : Bytes :=
  Spec.chain p (outBytes m (z.sig+i*r.n) r.n) j (15-j) (outBytes m z.seed r.n)
    {z.address with word2 := i}

theorem lane_block (l : Layout r) (k : Slots r) (f : MemFrame m m1 (laneWrites r sp)) :
    MemFrame m m1 [(sp-248,sp+r.acc+208)] := sub_lane f l k

theorem Phase.point (h : Phase r) (e : Space r z s.mem) (v : Cell r z s a i j)
    (pc : s.rip = BitVec.ofNat 64 r.head)
    (p : Spec.Params) (fam : p.family = .shake) (hn : p.n = r.n) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      Core r z t i ∧ (r.n ≠ 24 → t.mem.readLE (z.sp+r.idx) 8 = i) ∧
      MemFrame s.mem t.mem (laneWrites r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = endpoint r z s.mem p i j := by
  have hi := v.lt
  have sm := v.blocks
  have hj := v.step
  have k := h.protectedSlots
  have sep := e.seedApart
  have fsz : r.frame = r.acc+264 := rfl
  refine bind (h.start e v pc) ?_
  rintro t tp rt ⟨ct,tj,bt,ix,ft,vt⟩
  have loop := h.toStep.loop h.safe (e.lane h.layout k ft rt) ct tp tj (by omega) bt p fam hn (15-j) (by omega)
  rw [Nat.add_sub_of_le hj,ite_eq_left rfl] at loop
  refine loop.mono ?_
  rintro u ⟨cu,_,fu,vu⟩
  have f := step_sub h.layout fu
  refine ⟨cu,fun x => (fu.readLE _ _ (k.chain z.sp x).1).trans (ix x),
    ft.trans f (fun _ _ o => ⟨o,o⟩),?_⟩
  rw [vu,vt,bytes_frame (sub_lane ft h.layout k) _ _ (by simp;omega)];rfl

end Recovery
end HarnessX86.Process
