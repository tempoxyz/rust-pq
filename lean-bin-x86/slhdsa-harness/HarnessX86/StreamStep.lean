import HarnessX86.Stream
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Stream
variable {l : ByteLoop} {buf ret : Nat} {dyn : Bool}

theorem Code.cross (c : Code l buf ret dyn) (s : State) (sp a i : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (rs : s.regs l.src = BitVec.ofNat 64 a) (ri : s.regs l.idx = BitVec.ofNat 64 i)
    (r0 : s.regs 0 = 135) (rb : s.regs buf = BitVec.ofNat 64 (sp+l.dst)) (hi : i < l.len)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47) (ha : a+l.disp+l.len ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true)
    (hr : s.mem.accessible (a+l.disp) l.len false)
    (hm : s.mem.readLE (sp+l.dst+200) 8 = 135) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      Keep l.idx s t ∧ t.regs l.idx = s.regs l.idx ∧ t.regs 0 = 0 ∧
      MemFrame s.mem t.mem (rateAreas sp l.dst) ∧ t.mem.readLE (sp+l.dst+200) 8 = 0 ∧
      sponge t.mem (sp+l.dst) = Spec.Keccak.feed (sponge s.mem (sp+l.dst)) (s.mem.bytes (a+l.disp+i)) := by
  refine bind (c.last s sp a i pc r4 rs ri r0 rb hi (by omega) up ha hw hr hm) ?_
  rintro t pt rt ⟨t4,t7,st,mt⟩
  have ft : MemFrame s.mem t.mem (rateAreas sp l.dst) := by
    rw [mt]
    exact (feedAt_frame _ _ _ _ (by decide)).trans (memFrame_writeLE' _ _ _ _)
      (by simp [rateAreas];intros;omega)
  have gt := g.frame ft rt (by simp [rateAreas];omega)
  have ra : t.mem.readLE (sp-8) 8 = ret := by
    rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := c.safe.2;omega)]
  refine chain (perm_call t sp (sp+l.dst) ret pt t4 t7 ra c.safe.2 (Or.inr c.safe.1)
    (by omega) (by omega) (by omega)
    (by rw [ft.accessible];exact accessible_mono _ hw (by omega) (by omega))
    (by rw [ft.accessible];exact accessible_mono _ hw (by omega) (by omega)) gt.data) ?_
  rintro u pu ⟨u4,su,fu,eu⟩
  have f : MemFrame s.mem u.mem (rateAreas sp l.dst) :=
    ft.trans fu (by simp [rateAreas]; intros; omega)
  refine (c.reset u sp pu u4 up
    (by rw [f.accessible];exact accessible_mono _ hw (by omega) (by omega))).mono ?_
  rintro v ⟨v0,v4,sv,mv⟩
  have sr := (st.trans su).trans sv
  refine ⟨keepOfSaved sr (v4.trans (u4.trans r4.symm)),c.idx sr,v0,?_,?_,?_⟩
  · rw [mv];exact memFrame_write_in f _ _ _ (by simp [rateAreas];intros;omega)
  · rw [mv,readLE_writeLE_self,Nat.zero_mod]
  · simp only [sponge, Spec.Keccak.feed, hm, Nat.reduceAdd, ite_true]
    rw [mv,lanesAt_write_apart _ _ _ _ _ (by omega),readLE_writeLE_self,Nat.zero_mod,eu,mt,
        lanesAt_write_apart _ _ _ _ _ (by omega),feedAt,lanesAt_write_apart _ _ _ _ _ (by omega),
        lanes_xorAt _ _ _ _ (by decide)]
    all_goals rfl

theorem Code.one (c : Code l buf ret dyn) (s : State) (sp a i pos : Nat)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (rs : s.regs l.src = BitVec.ofNat 64 a) (ri : s.regs l.idx = BitVec.ofNat 64 i)
    (r0 : s.regs 0 = BitVec.ofNat 64 pos) (rb : s.regs buf = BitVec.ofNat 64 (sp+l.dst))
    (hi : i < l.len) (hp : pos < 136)
    (lo : 0x230000 ≤ sp) (up : sp+l.dst+208 ≤ 2^47) (ha : a+l.disp+l.len ≤ 2^47)
    (hw : s.mem.accessible (sp-248) (248+l.dst+208) true)
    (hr : s.mem.accessible (a+l.disp) l.len false)
    (hm : s.mem.readLE (sp+l.dst+200) 8 = pos) (g : Tables s.mem) :
    ReachesRet image (BitVec.ofNat 64 l.latch) s fun t =>
      Keep l.idx s t ∧ t.regs l.idx = s.regs l.idx ∧
      t.regs 0 = BitVec.ofNat 64 (t.mem.readLE (sp+l.dst+200) 8) ∧
      MemFrame s.mem t.mem (rateAreas sp l.dst) ∧ t.mem.readLE (sp+l.dst+200) 8 < 136 ∧
      sponge t.mem (sp+l.dst) = Spec.Keccak.feed (sponge s.mem (sp+l.dst)) (s.mem.bytes (a+l.disp+i)) := by
  by_cases e : pos = 135
  · rw [e] at hm r0
    refine (c.cross s sp a i pc r4 rs ri r0 rb hi lo up ha hw hr hm g).mono ?_
    rintro t ⟨r,ti,t0,f,tp,et⟩
    exact ⟨r,ti,by rw [t0,tp];rfl,f,by omega,et⟩
  refine (c.body s sp a i pos pc r4 rs ri r0 hi (by omega) up ha
    (accessible_mono _ hw (by omega) (by omega)) hr hm).mono ?_
  rintro t ⟨t0,ti,rt,mt⟩
  have hp' : t.mem.readLE (sp+l.dst+200) 8 = pos+1 := by
    rw [mt,feedAt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine ⟨keepOfHeld rt,ti,by rw [hp',t0],?_,by omega,?_⟩
  · rw [mt]
    exact (feedAt_frame _ _ _ _ (by omega)).mono (fun _ _ h => h.2)
  · rw [mt,feedAt_ok _ _ _ _ (by omega) hm]

end Stream
end HarnessX86.Process
