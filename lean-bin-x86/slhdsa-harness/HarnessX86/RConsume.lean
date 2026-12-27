import HarnessX86.RStatic
import HarnessX86.RFold
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

structure Body (r : R) : Prop extends Phase r where
  inject : Inject r
  turn : Turn r

theorem body16 : Body v16 := ⟨phase16,inject16,turn16⟩

theorem body24 : Body v24 := ⟨phase24,inject24,turn24⟩

theorem body32 : Body v32 := ⟨phase32,inject32,turn32⟩

structure Ready (r : R) (z : Args) (s : State) (i : Nat) : Prop where
  core : Core r z s i
  idx : Index r s z.sp z.sig i (r.count+z.hp)
  pos : s.mem.readLE (z.sp+r.acc+200) 8 < 136

theorem Body.consume (h : Body r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.done) (pos : s.mem.readLE (z.sp+r.acc+200) 8 < 136) :
    ReachesRet image (BitVec.ofNat 64 r.fold.done) s fun v =>
      Core r z v i ∧ MemFrame s.mem v.mem (rowWrites r z.sp) ∧
      v.mem.readLE (z.sp+r.acc+200) 8 < 136 ∧
      sponge v.mem (z.sp+r.acc) =
        (outBytes s.mem (z.sp+r.x) r.n).foldl Spec.Keccak.feed (sponge s.mem (z.sp+r.acc)) ∧
      (r.n ≠ 24 → v.mem.readLE (z.sp+r.idx) 8 = s.mem.readLE (z.sp+r.idx) 8) := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  refine bind (h.inject s z i _ pc c al (by omega) (e.wr (by omega) (by omega)) rfl) ?_
  rintro t tp rt ⟨ct,t0,tj,t5,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp+r.aa,z.sp+r.aa+r.n)] := by rw [mt];exact copy_frame ..
  have et := e.pass ft rt (by simp;omega)
  have pe := ft.readLE (z.sp+r.acc+200) 8 (by simp;omega)
  have sep : Outside (z.sp+r.aa) r.n (rateAreas z.sp r.acc) := by simp [rateAreas];omega
  refine (h.stream.run t z.sp z.sp l.positive tp ct.stack ct.stack tj t5 (by simp [Stream.Bound])
    (by rw [t0];exact congrArg _ pe.symm)
    (by change t.mem.readLE (z.sp+r.acc+200) 8 < 136;rw [pe];exact pos)
    (by omega) (by change z.sp+r.acc+208 ≤ _;omega)
    (by change z.sp+r.aa+r.n ≤ _;omega) sep
    (et.wr (by omega) (by change z.sp-248+(248+r.acc+208) ≤ _;omega))
    (et.rd (by omega) (by change z.sp+r.aa+r.n ≤ _;omega)) et.const).mono ?_
  rintro v ⟨kv,fv,pv,ev⟩
  change MemFrame t.mem v.mem (rateAreas z.sp r.acc) at fv
  change sponge v.mem (z.sp+r.acc) =
    (outBytes t.mem (z.sp+r.aa) r.n).foldl _ (sponge t.mem (z.sp+r.acc)) at ev
  refine ⟨ct.keep h.live kv,ft.trans fv (by simp [rateAreas,rowWrites,laneWrites];intros;omega),pv,?_,?_⟩
  · rw [ev,sponge_frame ft _ (by simp;omega),mt,copy_out]
  · intro nn
    have sepI := h.protectedSlots.chain z.sp nn
    have az := sepI.1
    simp [stepWrites,ab] at az
    rw [fv.readLE _ _ sepI.2.2,ft.readLE _ _ (by simp;omega)]

end Recovery
end HarnessX86.Process
