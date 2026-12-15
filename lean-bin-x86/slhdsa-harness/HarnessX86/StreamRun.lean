import HarnessX86.StreamStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Stream
variable {l : ByteLoop} {buf ret : Nat} {dyn : Bool}

theorem Code.loop (c : Code l buf ret dyn) (sp a : Nat)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47) (ha : a+l.disp+l.len ≤ 2^47)
    (outside : Outside (a+l.disp) l.len (rateAreas sp l.dst)) (k : Nat) :
    ∀ (s : State) (i : Nat), i+k = l.len →
      s.rip = BitVec.ofNat 64 (if i=l.len then l.done else l.head) →
      s.regs 4 = BitVec.ofNat 64 sp → s.regs l.src = BitVec.ofNat 64 a →
      s.regs l.idx = BitVec.ofNat 64 i → s.regs buf = BitVec.ofNat 64 (sp+l.dst) →
      Bound dyn s l.len → s.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+l.dst+200) 8) →
      s.mem.readLE (sp+l.dst+200) 8 < 136 → s.mem.accessible (sp-248) (248+l.dst+208) true →
      s.mem.accessible (a+l.disp) l.len false → Tables s.mem →
      ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
        Keep l.idx s t ∧ MemFrame s.mem t.mem (rateAreas sp l.dst) ∧
        t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
        sponge t.mem (sp+l.dst) = (outBytes s.mem (a+l.disp+i) k).foldl Spec.Keccak.feed
          (sponge s.mem (sp+l.dst)) := by
  induction k with
  | zero =>
    intro s i hi pc _ _ _ _ _ _ hp _ _ _
    rw [ite_eq_left (by omega : i = l.len)] at pc
    exact ReachesRet.done pc ⟨fun _ _ _ => rfl,MemFrame.refl _ _,hp,rfl⟩
  | succ k ih =>
    intro s i hi pc r4 rs ri rb b r0 hp hw hr g
    rw [ite_eq_right (by omega : i ≠ l.len)] at pc
    refine bind (c.one s sp a i _ pc r4 rs ri r0 rb (by omega) hp lo up ha hw hr rfl g) ?_
    rintro t pt rt ⟨st,ti,t0,ft,tp,et⟩
    have gt := g.frame ft rt (by simp [rateAreas];omega)
    have aux : l.len < 2^47 := by
      have oa := outside
      simp [rateAreas] at oa
      omega
    refine chain (c.step t i pt (ti.trans ri) (by omega) aux (c.pass st b)) ?_
    rintro u pu ⟨u0,ui,su,mu⟩
    have ru := st.trans (keepOfHeld su)
    have idx := c.index
    have u4 := (ru 4 (by decide) (by simp at idx;omega)).trans r4
    refine (ih u (i+1) (by omega) pu u4 ((ru _ c.src.1 c.src.2).trans rs) ui
      ((ru _ c.aux.1 c.aux.2).trans rb) (c.pass ru b) (by rw [u0,t0,mu])
      (by rw [mu];exact tp) (by rw [mu,ft.accessible];exact hw)
      (by rw [mu,ft.accessible];exact hr) (by rw [mu];exact gt)).mono ?_
    rintro v ⟨sv,fv,vp,ev⟩
    rw [mu] at fv ev
    refine ⟨ru.trans sv,ft.trans fv (fun _ _ h => ⟨h,h⟩),vp,?_⟩
    rw [ev,et,bytes_frame ft _ _ (outside.of_sub (by omega) (by omega)),
      out_cons,List.foldl_cons,Nat.add_assoc (a+l.disp) i]

theorem Code.run (c : Code l buf ret dyn) (s : State) (sp a : Nat) (pos : 0 < l.len)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (rs : s.regs l.src = BitVec.ofNat 64 a) (ri : s.regs l.idx = 0)
    (rb : s.regs buf = BitVec.ofNat 64 (sp+l.dst)) (b : Bound dyn s l.len)
    (r0 : s.regs 0 = BitVec.ofNat 64 (s.mem.readLE (sp+l.dst+200) 8))
    (hp : s.mem.readLE (sp+l.dst+200) 8 < 136)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47) (ha : a+l.disp+l.len ≤ 2^47)
    (outside : Outside (a+l.disp) l.len (rateAreas sp l.dst))
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true)
    (hr : s.mem.accessible (a+l.disp) l.len false) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      Keep l.idx s t ∧ MemFrame s.mem t.mem (rateAreas sp l.dst) ∧
      t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
      sponge t.mem (sp+l.dst) =
        (outBytes s.mem (a+l.disp) l.len).foldl Spec.Keccak.feed (sponge s.mem (sp+l.dst)) :=
  c.loop sp a lo up ha outside l.len s 0 (Nat.zero_add _)
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt pos))];exact pc) r4 rs ri rb b r0 hp hw hr g

end Stream
end HarnessX86.Process
