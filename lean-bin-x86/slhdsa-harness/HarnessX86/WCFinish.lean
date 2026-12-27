import HarnessX86.WCStart
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

def deliver (m : Memory) (sp d len : Nat) :=
  (m.writeLE (d+16) 8 len).writeLE d 16 (m.readLE sp 16)

theorem deliver_ok (e : Pool m off) (v : Vec m sp ptr cap off xs) (pos : 0 < cap)
    (lo : cursor+8 ≤ d) :
    MemFrame m (deliver m sp d xs.length) [(d,d+24)] ∧
    Vec (deliver m sp d xs.length) d ptr cap off xs := by
  obtain ⟨p0,_,p1⟩ := v.right e pos
  have len := v.fits
  have c : cursor < 2^64 := by decide
  have f : MemFrame m (deliver m sp d xs.length) [(d,d+24)] := by
    unfold deliver
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  refine ⟨f,?_,?_,?_,(bytes_frame f _ _ (by simp;omega)).trans v.value,len,v.addr,v.prior⟩
  · unfold deliver
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.sub_self,
      Nat.pow_zero,Nat.div_one,readLE_mod _ _ _ _ (by decide),v.head]
  · unfold deliver
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.add_sub_cancel_left,
      readLE_div _ _ _ _ (by decide),Nat.mod_eq_of_lt (readLE_lt _ _ _),v.pointer]
  · unfold deliver
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem finish (s t : State) (sp d len ret : Nat) (pc : t.rip = 0x223f25#64)
    (h4 : t.regs 4 = BitVec.ofNat 64 sp) (h3 : t.regs 3 = BitVec.ofNat 64 d)
    (h5 : t.regs 5 = BitVec.ofNat 64 len) (ls : sp+96 ≤ d) (hi : d+24 ≤ 2^47)
    (hr : ret < 2^47) (hl : len < 2^47)
    (hw : t.mem.accessible sp 96 true) (hd : t.mem.accessible d 24 true)
    (h : slots s t.mem (sp+40) savedList) (ra : t.mem.readLE (sp+88) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4 = BitVec.ofNat 64 (sp+96) ∧ saved s u ∧ u.mem = deliver t.mem sp d len := by
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc] at g3 g12 g13 g14 g15 g5
  janus64_run
  all_goals simp [deliver,saved,setRegF] <;> bv_omega

end Context
end HarnessX86.Process
