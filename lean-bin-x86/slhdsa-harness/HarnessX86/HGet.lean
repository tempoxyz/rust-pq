import HarnessX86.HReturn
import HarnessX86.HSpace
import HarnessX86.Memset
import HarnessX86.Vector
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}
open Arena
variable {p : Nat} {bs : Bytes}

def fresh (sp off n : Nat) := [(sp-8,sp),(cursor,cursor+8),(Arena.base+off,Arena.base+off+n)]

theorem Back.obtainBytes (b : Back z) (s : State) (sp off n : Nat) (e : Space s.mem sp)
    (g : Shared s.mem off) (pc : s.rip = BitVec.ofNat 64 z.alloc)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (hn : s.mem.readLE (sp+8) 8 = n)
    (np : 0 < n) (bound : off+n ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 z.afterSet) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = BitVec.ofNat 64 n ∧
      u.regs 14 = BitVec.ofNat 64 (Arena.base+off) ∧ Pool u.mem (off+n) ∧
      MemFrame s.mem u.mem (fresh sp off n) := by
  have lo := e.lo
  have hi := e.hi
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have top : limit < 2^47 := by decide
  have ra : z.afterSet < 2^47 := by have := b.bound;unfold H.afterSet;omega
  refine chain (b.allocate s sp n off pc h4 lo hi (e.wr (by omega) (by omega)) hn np bound
    g.pool.endAt g.pool.cnt g.fill) ?_
  rintro t tp ⟨t4,t7,t6,t2,t3,t14,mt⟩
  refine (memset_zero t tp (Arena.base+off) n (sp-8) z.afterSet t7 t6 t2 t4 (by omega)
    (by rw [mt];exact g.pool.wr (by omega) (by omega)) (by omega) (by omega) ra
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])
    (by rw [mt];exact accessible_read_of_write _ (e.wr (by omega) (by omega)))).mono ?_
  rintro u ⟨_,u4,su,mu⟩
  have f : MemFrame s.mem u.mem (fresh sp off n) := by
    rw [mu,mt]
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp [fresh] <;> intros <;> omega)
  refine ⟨by rw [u4,Nat.sub_add_cancel (by omega)],su.r3.trans t3,su.r14.trans t14,
    g.pool.advance f (by simp [fresh];omega) bound ?_,f⟩
  rw [mu,mt,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
    readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

structure Header (m : Memory) (d p n : Nat) : Prop where
  cap : m.readLE d 8 = n
  ptr : m.readLE (d+8) 8 = p
  len : m.readLE (d+16) 8 = n

theorem Header.pass (h : Header m d p n) {rs} (f : MemFrame m m1 rs)
    (o : Outside d 24 rs) : Header m1 d p n :=
  ⟨(f.readLE _ _ (o.of_sub (by omega) (by omega))).trans h.cap,
    (f.readLE _ _ (o.of_sub (by omega) (by omega))).trans h.ptr,
    (f.readLE _ _ (o.of_sub (by omega) (by omega))).trans h.len⟩

theorem header_ok (m : Memory) (d p n : Nat) (hp : p < 2^47) (hn : n < 2^47) :
    MemFrame m (header m d p n) [(d,d+24)] ∧ Header (header m d p n) d p n := by
  unfold header
  constructor
  · repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  constructor <;>
    (repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)])
  all_goals rw [Nat.mod_eq_of_lt (by omega)]

end HMsg
end HarnessX86.Process
