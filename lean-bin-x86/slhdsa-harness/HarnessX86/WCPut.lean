import HarnessX86.WCPrepare
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

namespace Part
variable {j : Part}

theorem Area.capBound (e : Area m sp off) (v : Vec m sp ptr cap off xs) (pos : 0 < cap) :
    ptr+cap ≤ cursor ∧ cap ≤ limit := by
  have := e.pool.free
  obtain ⟨a,b,c⟩ := v.right e.pool pos
  omega

/-- Reaching the copy join also covers the branch that skips an empty input. -/
theorem put (j : Part) (s : State) (sp off ptr cap a : Nat) (xs ys : Bytes)
    (e : Area s.mem sp off) (v : Vec s.mem sp ptr cap off xs) (pos : 0 < cap)
    (pc : s.rip = BitVec.ofNat 64 (if ys.length=0 then j.copied else j.ready))
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (arg : s.regs j.arg = BitVec.ofNat 64 ys.length)
    (r : j.fresh s ptr xs.length cap) (b : xs.length+ys.length ≤ cap)
    (adr : s.mem.readLE (sp+j.slot) 8 = a) (src : outBytes s.mem a ys.length = ys)
    (ai : inputBase ≤ a) (ah : a+ys.length ≤ bssEnd) :
    ReachesRet image (BitVec.ofNat 64 j.copied) s fun t =>
      held s t ∧ j.readyRegs t ptr xs.length cap ∧ Area t.mem sp off ∧
      t.mem.readLE sp 8 = cap ∧ t.mem.readLE (sp+8) 8 = ptr ∧
      outBytes t.mem ptr (xs.length+ys.length) = xs ++ ys ∧
      MemFrame s.mem t.mem [(sp-8,sp),(ptr,ptr+cap)] := by
  by_cases zero : ys.length = 0
  · have isNil := List.eq_nil_of_length_eq_zero zero
    rw [ite_eq_left zero] at pc
    exact ReachesRet.done pc ⟨by simp [held],r.done,e,v.head,v.pointer,
      by rw [isNil,List.append_nil,List.length_nil,Nat.add_zero,v.value],MemFrame.refl _ _⟩
  rw [ite_eq_right zero] at pc
  obtain ⟨lp,up,hp⟩ := v.right e.pool pos
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have l : cursor+8 = inputBase := rfl
  have lo := e.lo
  have hi := e.hi
  have wa := e.wr (a:=sp-8) (n:=48) (by omega) (by omega)
  have wa' := e.wr (a:=sp-8) (n:=8) (by omega) (by omega)
  have dest := e.pool.wr (a:=ptr+xs.length) (n:=ys.length) (by omega) (by omega)
  have read : s.mem.accessible a ys.length false :=
    accessible_mono _ e.input ai (by unfold bssEnd at ah;omega)
  have hr := (live j).2.1
  refine chain ((code j).copy s sp a ptr xs.length cap ys.length pc h4 arg r adr
    (by omega) hi (by omega) (by omega) wa e.pool.got.1 e.pool.got.2) ?_
  rintro t tp ⟨t4,t7,t6,t2,t3,t12,t14,rt,mt⟩
  refine (memcpy t tp (ptr+xs.length) a ys.length (sp-8) j.copied t7 t6 t2 t4
    (by omega) (by omega) (by omega) (by rw [mt];exact dest) (by rw [mt];exact read)
    (by omega) (by omega) hr (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])
    (by rw [mt];exact accessible_read_of_write _ wa')).mono ?_
  rintro u ⟨_,u4,su,mu⟩
  have f0 : MemFrame s.mem t.mem [(sp-8,sp-8+8)] := by rw [mt]; exact memFrame_writeLE' _ _ _ _
  have f1 : MemFrame t.mem u.mem [(ptr+xs.length,ptr+xs.length+ys.length)] := by
    rw [mu];exact copy_frame _ _ _ _
  have f := f0.trans f1 (rs'' := [(sp-8,sp),(ptr,ptr+cap)]) (by simp;intros;omega)
  refine ⟨⟨by rw [u4,h4,Nat.sub_add_cancel (by omega)],su.r3.trans t3,su.r12.trans t12,su.r14.trans t14⟩,
    rt.pass su,e.pass f (e.pool.pass f (by simp;omega) (by simp;omega)),
    (f.readLE _ _ (by simp;omega)).trans v.head,(f.readLE _ _ (by simp;omega)).trans v.pointer,?_,f⟩
  rw [out_join,bytes_frame f1 ptr _ (by simp),bytes_frame f0 ptr _ (by simp;omega),v.value,
    mu,out_copy,bytes_frame f0 _ _ (by simp;omega),src]

end Part

end Context
end HarnessX86.Process
