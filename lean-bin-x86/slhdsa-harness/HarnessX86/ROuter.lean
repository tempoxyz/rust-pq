import HarnessX86.RConsume
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

theorem Body.row (h : Body r) (e : Space r z s.mem)
    (d : Static r z s.mem ptr ds pk sig) (v : Ready r z s i) (lt : i < r.count)
    (pc : s.rip = BitVec.ofNat 64 r.head) (p : Spec.Params) (prof : Profile r p) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=r.count then r.last else r.head)) s fun u =>
      Ready r z u (i+1) ∧ MemFrame s.mem u.mem (rowWrites r z.sp) ∧
      sponge u.mem (z.sp+r.acc) = (chainVal p z pk sig ds i).foldl Spec.Keccak.feed
        (sponge s.mem (z.sp+r.acc)) := by
  have k := h.protectedSlots
  have l := h.layout
  have hi := e.hi
  have cell := d.cell e v.core v.idx lt
  refine bind (h.toPhase.point e cell pc p prof.family prof.width) ?_
  rintro t tp rt ⟨ct,ix,ft,et⟩
  have et' := e.lane l k ft rt
  have out := k.state z.sp
  have pos : t.mem.readLE (z.sp+r.acc+200) 8 < 136 := by
    rw [ft.readLE _ _ (out.of_sub (by omega) (by omega))];exact v.pos
  refine chain (h.consume et' ct tp pos) ?_
  rintro u up ⟨cu,fu,pu,eu,ixu⟩
  have f : MemFrame s.mem u.mem (rowWrites r z.sp) := ft.trans fu (fun _ _ h => ⟨h.2,h⟩)
  have du := d.pass h.toPhase e f
  refine (h.turn u z i up cu lt (by omega)
    (by rw [f.accessible];exact e.wr (by omega) (by omega))
    du.len du.blocks (fun nn => (ixu nn).trans (ix nn)) du.sigLoc).mono ?_
  rintro w ⟨cw,iw,mw⟩
  rw [et,d.endpoint p prof lt,sponge_frame ft _ out] at eu
  exact ⟨⟨cw,iw,by rw [mw];exact pu⟩,by rw [mw];exact f,by rw [mw];exact eu⟩

theorem Body.loop (h : Body r) (e : Space r z s.mem)
    (d : Static r z s.mem ptr ds pk sig) (v : Ready r z s 0)
    (pc : s.rip = BitVec.ofNat 64 r.head) (p : Spec.Params) (prof : Profile r p)
    (k : Nat) (hk : k ≤ r.count) :
    ReachesRet image (BitVec.ofNat 64 (if k=r.count then r.last else r.head)) s fun u =>
      Ready r z u k ∧ MemFrame s.mem u.mem (rowWrites r z.sp) ∧
      sponge u.mem (z.sp+r.acc) = ((List.range k).flatMap (chainVal p z pk sig ds)).foldl
        Spec.Keccak.feed (sponge s.mem (z.sp+r.acc)) := by
  induction k with
  | zero =>
    rw [ite_eq_right (by unfold R.count;omega : 0 ≠ r.count)]
    exact ReachesRet.done pc ⟨v,MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨vt,ft,et⟩
    rw [ite_eq_right (by omega : k ≠ r.count)] at tp
    have lo := e.lo
    have : 0x230000 ≤ bssEnd := by decide
    have fm := lane_top h.layout h.protectedSlots ft
    have e' := e.pass fm rt (by simp;omega)
    refine (h.row e' (d.pass h.toPhase e ft) vt hk tp p prof).mono ?_
    rintro u ⟨vu,fu,eu⟩
    refine ⟨vu,ft.trans fu (fun _ _ o => ⟨o,o⟩),?_⟩
    rw [eu,et,List.range_succ,List.flatMap_append,List.foldl_append]
    simp

end Recovery
end HarnessX86.Process
