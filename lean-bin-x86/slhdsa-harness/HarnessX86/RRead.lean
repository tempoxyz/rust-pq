import HarnessX86.RUpdate
import HarnessX86.RClean
import HarnessX86.RPad
import HarnessX86.RAbsorb
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def Fetch (r : R) (src : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.perm → s.regs 4 = BitVec.ofNat 64 sp →
    sp+r.acc ≤ 2^47 → s.mem.accessible sp r.acc true →
    ReachesRet image (BitVec.ofNat 64 r.update) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem [(sp+r.tmp,sp+r.tmp+r.n)] ∧
      outBytes t.mem (sp+src) r.n = outBytes s.mem (sp+r.aa) r.n

theorem fetch16 : Fetch v16 96 := by
  intro s sp pc _ _ _
  exact ReachesRet.done pc ⟨by simp [stable],MemFrame.refl _ _,rfl⟩

theorem fetchLoop {hd : Nat} (l : Layout r)
    (pro : ∀ s : State, s.rip = BitVec.ofNat 64 r.perm →
      ReachesRet image (BitVec.ofNat 64 hd) s fun t =>
        t.regs 0 = 0 ∧ t.regs 5 = 0 ∧ stable s t ∧ t.mem = s.mem)
    (pull : Stream.Pull hd r.update 5 r.tmp r.aa r.n r.acc) : Fetch r r.tmp := by
  intro s sp pc h4 ht hw
  refine chain (pro s pc) ?_
  rintro t tp ⟨t0,t5,kt,mt⟩
  refine (pull.loop (by decide) (.inl l.tmp) sp ht r.n t 0 (Nat.zero_add _)
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt l.positive))];exact tp) (kt.2.1.trans h4)
    t0 t5 (by rw [mt];exact hw)).mono ?_
  rintro u ⟨ku,mu⟩
  rw [mu,mt]
  exact ⟨kt.trans (stable.pull ku),copy_frame ..,copy_out ..⟩

theorem fetch24 : Fetch v24 16 := by
  refine fetchLoop layout24 ?_ pull24
  intro s pc
  janus64_run until [0x21f768]
  simp [stable,setRegF]

theorem fetch32 : Fetch v32 16 := by
  refine fetchLoop layout32 ?_ pull32
  intro s pc
  janus64_run until [0x223008]
  simp [stable,setRegF]

structure Step (r : R) : Prop extends Engine r where
  zero : Clean r r.copy2 r.pad
  pad : Pad r
  deliver : ∃ a, Fetch r a ∧ Update r a

theorem step16 : Step v16 := ⟨engine16,clean16,pad16,96,fetch16,update16⟩
theorem step24 : Step v24 := ⟨engine24,clean24,pad24,16,fetch24,update24⟩
theorem step32 : Step v32 := ⟨engine32,clean32,pad32,16,fetch32,update32⟩

theorem Step.ready (h : Step r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.body) (rj : s.regs r.jr = BitVec.ofNat 64 j)
    (hi : i < 256) (hj : j < 15) (b : Fields r z s.mem i) :
    ReachesRet image (BitVec.ofNat 64 r.copy2) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem (ab r z.sp) ∧
      sponge t.mem (z.sp+r.aa) =
        (chainInput r z i j s.mem).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n+32+r.n := by
  have l := h.layout
  have bound := l.size
  have gap := l.between
  have endB := l.above
  have fr : r.frame = r.acc+264 := rfl
  have top := e.hi
  have lo := e.lo
  have al := e.align
  have bs : 0x230000 ≤ bssEnd := by decide
  refine bind (h.toEngine.absorb e c pc rj hi hj b) ?_
  rintro t tp rt ⟨kt,ft,it,pt⟩
  have ct := c.pass h.live kt
  refine (h.copyBA.run (e.ab ft rt) tp ct.stack ct.ar ct.br l.copy2
    (by omega) (by omega) (by omega)).mono ?_
  rintro u ⟨ku,fu,eu⟩
  exact ⟨kt.trans ku,ft.trans fu (by simp [ab];intros;omega),eu.trans it,
    (congrArg Prod.snd eu).trans pt⟩

end Recovery
end HarnessX86.Process
