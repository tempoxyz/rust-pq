import HarnessX86.NConfig
import HarnessX86.Spill
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

theorem Env.wr (e : Env n z h m) (l : z.sp-room h ≤ a) (b : a+k ≤ z.sp+n.frame) :
    m.accessible a k true :=
  accessible_mono _ e.stack l (by have := e.lo;omega)

theorem Env.slice (e : Env n z h m) (l : z.sp ≤ a) (b : a+k ≤ z.sp+n.frame) :
    Hash.Slice m z.sp a k :=
  ⟨Nat.le_trans b e.hi,Or.inr l,accessible_read_of_write _ (e.wr (by omega) b)⟩

theorem Env.pkSlice (e : Env n z h m) : Hash.Slice m z.sp z.pk n.n :=
  ⟨e.pkTop,Or.inr (by have := e.pkLo;omega),e.pk⟩

theorem Env.skSlice (e : Env n z h m) : Hash.Slice m z.sp z.sk n.n :=
  ⟨e.skTop,Or.inr (by have := e.skLo;omega),e.sk⟩

theorem Env.min (e : Env n z h m) : 0x230000+808 ≤ z.sp := by
  have := e.lo;unfold room at this;omega

theorem Env.hashWr (e : Env n z h m) : m.accessible (z.sp-808) 808 true :=
  e.wr (by unfold room;omega) (by have := e.min;omega)

theorem Env.bounds (e : Env n z h m) : z.tree < 2^64 ∧ z.kp < 2^32 := by
  rw [← e.tree,← e.kp];exact ⟨readLE_lt ..,readLE_lt ..⟩

theorem Env.layer (e : Env n z h m) : m.readLE (z.ad+8) 4 = 0 := by
  have full := e.kind
  rw [readLE_add m _ 4 4] at full
  have := readLE_lt m (z.ad+8) 4
  omega

def inside (n : N) (z : Args) (h : Nat) := [(z.sp-room h,z.sp+n.frame-8)]

theorem Env.pass (e : Env n z h m) (f : MemFrame m m1 (inside n z h)) (r : m1.regions=m.regions) :
    Env n z h m1 := by
  have := e.lo
  have := e.adLo
  exact ⟨e.lo,e.hi,e.al,e.dst,e.top,(f.accessible _ _ _).trans e.stack,
    (f.accessible _ _ _).trans e.out,e.skLo,e.skTop,(f.accessible _ _ _).trans e.sk,
    e.pkLo,e.pkTop,(f.accessible _ _ _).trans e.pk,e.adLo,e.adTop,(f.accessible _ _ _).trans e.readable,
    (f.readLE _ _ (by simp [inside];omega)).trans e.tree,(f.readLE _ _ (by simp [inside];omega)).trans e.kind,
    (f.readLE _ _ (by simp [inside];omega)).trans e.kp,e.constants.frame f r (by simp [inside];omega)⟩

theorem Env.same (e : Env n z h m) (f : MemFrame m m1 (inside n z h)) :
    outBytes m1 z.sk n.n = outBytes m z.sk n.n ∧ outBytes m1 z.pk n.n = outBytes m z.pk n.n := by
  have := e.skLo
  have := e.pkLo
  exact ⟨bytes_frame f _ _ (by simp [inside];omega),bytes_frame f _ _ (by simp [inside];omega)⟩

theorem Env.child (e : Env n z (h+1) m) (g : Layout n) (ok : k+n.n ≤ n.save) :
    Env n (Node.child n z k) h m := by
  have a := e.lo
  have b := e.hi
  have c := e.al
  have d := e.skLo
  have p := e.pkLo
  have z0 := e.adLo
  have fr : n.frame=n.save+56 := rfl
  have l := g.frame
  have roomEq : room (h+1)=room h+160 := by unfold room;omega
  refine ⟨?_,?_,?_,?_,?_,e.wr ?_ ?_,e.wr ?_ ?_,?_,e.skTop,e.sk,?_,e.pkTop,e.pk,?_,e.adTop,e.readable,
    e.tree,e.kind,e.kp,e.constants⟩ <;> (try dsimp only [Node.child]) <;> omega

theorem regs.pass (p : regs z s) (k : saved s t) : regs z t :=
  ⟨k.r3.trans p.1,k.r14.trans p.2.1,k.r15.trans p.2.2⟩

theorem narrow (f : MemFrame m m1 (core n z h)) : MemFrame m m1 (inside n z h) :=
  f.mono (by simp [core,inside,N.frame];intros;omega)

theorem wide (f : MemFrame m m1 (inside n z h)) (g : MemFrame m1 m2 (changed n z h)) :
    MemFrame m m2 (writes n z h) := by
  exact f.trans g (by simp [inside,changed,writes,core,N.frame];intros;omega)

end Node
end HarnessX86.Process
