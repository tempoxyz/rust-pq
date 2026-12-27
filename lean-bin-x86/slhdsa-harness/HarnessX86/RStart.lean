import HarnessX86.RSlots
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

structure Phase (r : R) : Prop extends Step r where
  safe : Safe r
  protectedSlots : Slots r
  load : Load r
  choose : Choose r r.compare

theorem phase16 : Phase v16 := ⟨step16,safe16,slots16,load16,choose16⟩

theorem phase24 : Phase v24 := ⟨step24,safe24,slots24,load24,choose24⟩

theorem phase32 : Phase v32 := ⟨step32,safe32,slots32,load32,choose32⟩

structure Cell (r : R) (z : Args) (s : State) (p i j : Nat) : Prop where
  core : Core r z s i
  idx : Index r s z.sp z.sig i (r.count+z.hp)
  pre : Constants r z s.mem
  digits : s.mem.readLE (z.sp+r.dp) 8 = p
  digit : s.mem.readLE (p+4*i) 4 = j
  byte : s.mem.accessible (p+4*i) 4 false
  below : p+4*i+4 ≤ z.sp
  sig : s.mem.accessible (z.sig+i*r.n) r.n false
  top : z.sig+i*r.n+r.n ≤ 2^47
  apart : z.sig+i*r.n+r.n ≤ z.sp ∨ z.sp+r.acc ≤ z.sig+i*r.n
  step : j ≤ 15
  lt : i < r.count
  blocks : r.count+z.hp < 256

theorem sub_lane (f : MemFrame m m1 (laneWrites r sp)) (l : Layout r) (k : Slots r) :
    MemFrame m m1 [(sp-248,sp+r.acc+208)] :=
  lane_top l k (f.mono (fun _ _ h => h.2))

theorem Space.lane (e : Space r z m) (l : Layout r) (k : Slots r)
    (f : MemFrame m m1 (laneWrites r z.sp)) (h : m1.regions = m.regions) : Space r z m1 := by
  have lo := e.lo
  have : 0x230000 ≤ bssEnd := by decide
  exact e.pass (sub_lane (f:=f) l k) h (by simp;omega)

theorem Phase.start (h : Phase r) (e : Space r z s.mem) (v : Cell r z s p i j)
    (pc : s.rip = BitVec.ofNat 64 r.head) :
    ReachesRet image (BitVec.ofNat 64 (if j=15 then r.done else r.body)) s fun t =>
      Core r z t i ∧ t.regs r.jr = BitVec.ofNat 64 j ∧
      (j < 15 → Fields r z t.mem i) ∧
      (r.n ≠ 24 → t.mem.readLE (z.sp+r.idx) 8 = i) ∧
      MemFrame s.mem t.mem (laneWrites r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = outBytes s.mem (z.sig+i*r.n) r.n := by
  have top := e.hi
  have fr : r.frame = r.acc+264 := rfl
  have k := h.protectedSlots
  have il := v.lt
  have bd := v.blocks
  have lo := e.lo
  refine chain (h.load s z.sp z.sig p i j _ pc v.core.stack v.idx e.align (by omega) bd v.step
    lo (by omega) v.below v.top v.apart (e.wr (by omega) (by omega)) v.byte v.sig v.digits v.digit) ?_
  rintro t tp ⟨kt,tj,mt⟩
  obtain ⟨ft,hkp,ix,val⟩ := startFrame k mt
  have ct := v.core.keep h.live kt
  refine (h.choose t z.sp i j tp ct.stack tj (by omega) v.step (by omega)
    (by rw [ft.accessible];exact e.wr (by omega) (by omega)) (hkp.trans (Nat.mod_eq_of_lt (by omega)))).mono ?_
  rintro u ⟨ku,mu⟩
  have fu : MemFrame t.mem u.mem [(z.sp+r.be+8,z.sp+r.be+12)] := by
    rw [mu];split
    · exact MemFrame.refl _ _
    · exact (memFrame_writeLE' _ _ _ _).mono (by simp)
  have f := ft.trans fu (rs'' := laneWrites r z.sp)
    (fun _ _ h => ⟨h.2.2.2.2,h.2.2.2.1,trivial⟩)
  have f' : MemFrame s.mem u.mem (rowWrites r z.sp) := f.mono (fun _ _ h => h.2)
  have ob := (k.keep z.sp).1
  have ot := (k.keep z.sp).2.1
  refine ⟨ct.pass h.live ku,(ku.index h.live).trans tj,?_,?_,f,?_⟩
  · intro hj
    refine ⟨⟨(f'.readLE _ _ (ob.of_sub (by omega) (by omega))).trans v.pre.layer,
      (f'.readLE _ _ ot).trans v.pre.tree,(f'.readLE _ _ (ob.of_sub (by omega) (by omega))).trans v.pre.node⟩,?_⟩
    rw [mu,ite_eq_right (by omega : j≠15),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · intro n
    rw [fu.readLE _ _ (k.chain z.sp n).2.1,ix n,Nat.mod_eq_of_lt (by omega)]
  · rw [bytes_frame fu _ _ (by have x := k.x z.sp;exact ⟨x.1,trivial⟩),val]

end Recovery
end HarnessX86.Process
