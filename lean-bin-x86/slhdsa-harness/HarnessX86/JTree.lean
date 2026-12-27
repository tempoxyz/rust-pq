import HarnessX86.JOutput
import HarnessX86.JCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

theorem transfer (h : Append.Held m a origin 0 ptr cap off xs)
    (pos : 0<cap) (sep : bssEnd≤d) :
    let u := moveHeader m a d xs.length
    MemFrame m u [(d,d+24)] ∧ Append.Held u d origin 0 ptr cap off xs := by
  intro u
  have b := h.vec.right h.pool pos
  have l := h.vec.fits
  have := Append.consts
  have f : MemFrame m u [(d,d+24)] := by
    unfold u moveHeader
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  refine ⟨f,⟨?_,?_,?_,(bytes_frame f _ _ (by simp;omega)).trans h.vec.value,l,h.vec.addr,h.vec.prior⟩,
    h.pool.pass f (by simp;omega) (by simp;omega),h.start,h.first,h.space,h.cost⟩
  · unfold u moveHeader
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.sub_self,
      Nat.pow_zero,Nat.div_one,readLE_mod _ _ _ _ (by decide),h.vec.head]
  · unfold u moveHeader
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.add_sub_cancel_left,
      readLE_div _ _ _ _ (by decide),Nat.mod_eq_of_lt (readLE_lt _ _ _),h.vec.pointer]
  · unfold u moveHeader
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

def changes (v : J) (z : Args) (origin : Nat) := (z.out,z.out+24) :: work v z origin

theorem withTree (l : Layout v) (move : Call v true) (finish : Publish v)
    (e : Env v z origin s.mem) (b : Pending v z origin ptr cap off s.mem xs z.hl)
    (sz : xs.length=v.n+z.fl) (pc : s.rip=BitVec.ofNat 64 v.nextH)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (r : live v.last z s) :
    ReachesRet image (BitVec.ofNat 64 v.finish) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (changes v z origin) ∧
      Append.Held t.mem z.out origin 0 ptr cap off (xs++outBytes s.mem z.hp z.hl) := by
  have := e.sum
  have := e.ht
  have := b.fits
  have := e.lo
  have := e.out
  refine chain (copy l move e b pc h4 r) ?_
  rintro t tp ⟨t4,tr,ft,fe,bt⟩
  have et := e.pass l ft
  refine (finish t z xs.length cap tp t4 tr et.fixed e.out e.hi (by omega)
    (et.stack (by omega) (by unfold J.frame;omega)) et.writeOut).mono ?_
  rintro u ⟨u4,mu⟩
  obtain ⟨g,bu⟩ := transfer (d:=z.out) bt (by omega) (by omega)
  rw [List.length_append,out_len] at g bu
  rw [mu]
  exact ⟨u4,fe.trans g (by simp [changes,work];intros;omega),bu⟩

end Serialize
end HarnessX86.Process
