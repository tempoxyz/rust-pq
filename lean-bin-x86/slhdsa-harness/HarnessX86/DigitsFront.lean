import HarnessX86.DigitsLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

def frontWrites (sp origin : Nat) :=
  [(sp-120,sp),(sp+8,sp+32),(sp+64,sp+120),(Arena.base+origin,cursor+8)]

theorem Front.split (c : Front z) (s : State) (sp d a origin : Nat) (msg : Bytes)
    (e : Space s.mem sp origin) (h : Source s.mem sp origin a z.n msg)
    (pc : s.rip = BitVec.ofNat 64 z.pc) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+120))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (hd : d < 2^47) (budget : origin+3072 ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 z.sums) s fun u =>
      ∃ p k last, VecState u.mem sp origin p k last (digs msg) ∧
        u.regs 4 = BitVec.ofNat 64 sp ∧ u.mem.readLE (sp+64) 8 = d ∧
        slots s u.mem (sp+72) pushes ∧ MemFrame s.mem u.mem (frontWrites sp origin) := by
  have lo := e.lo
  have bot : cursor+8 ≤ bssEnd := by decide
  have eq : Arena.base+limit = cursor := rfl
  have hs := h.outside
  refine chain (c.enter s sp d pc h4 h7 e.hi hd (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t0,t14,t5,t13,t12,t15,mt⟩
  obtain ⟨ft,st,dt,vt⟩ := startOK s t sp d origin e hd budget mt
  have v : Active t sp origin a 4 0 origin 0 0 (digs (msg.take 0)) :=
    ⟨vt,t4,t0,t5,t13,t14.trans h6,t12,t15,by decide⟩
  refine (c.loop sp origin a msg z.n t 4 0 origin 0 0 (Nat.zero_add _) v
    (h.pass ft (by simp [startArea];omega))
    (by rw [ite_eq_right (Ne.symm (Nat.ne_of_gt c.size.1))];exact tp)).mono ?_
  rintro u ⟨p,k,last,_,vu,u4,fu⟩
  have lastB := vu.space.pool.free
  exact ⟨p,k,last,vu,u4,(fu.readLE _ _ (by simp [region];omega)).trans dt,
    st.frame fu (by simp [region,pushes];omega),
    ft.trans fu (by simp [startArea,frontWrites,region];intros;omega)⟩

def moveHeader (m : Memory) (a d len : Nat) :=
  (m.writeLE (d+16) 8 len).writeLE d 16 (m.readLE a 16)

theorem Words_moved (h : Words m a ptr cap off ds) (p : Pool m off) (pos : 0 < cap)
    (sep : cursor ≤ d) :
    MemFrame m (moveHeader m a d ds.length) [(d,d+24)] ∧
    Words (moveHeader m a d ds.length) d ptr cap off ds := by
  have b := h.right p pos
  have small : cursor < 2^64 := by decide
  have l := h.fits
  have f : MemFrame m (moveHeader m a d ds.length) [(d,d+24)] := by
    unfold moveHeader
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  refine ⟨f,?_,?_,?_,h.values.pass f (by simp;omega),l,h.addr,h.prior⟩
  · unfold moveHeader
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.sub_self,
      Nat.pow_zero,Nat.div_one,readLE_mod _ _ _ _ (by decide),h.count]
  · unfold moveHeader
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.add_sub_cancel_left,
      readLE_div _ _ _ _ (by decide),Nat.mod_eq_of_lt (readLE_lt _ _ _),h.pointer]
  · unfold moveHeader
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

end Digits
end HarnessX86.Process
