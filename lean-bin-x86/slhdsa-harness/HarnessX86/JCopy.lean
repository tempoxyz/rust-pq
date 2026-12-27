import HarnessX86.JCall
import HarnessX86.JReserve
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

variable {ht : Bool}

theorem ready.pass (b : ready v z ht s len cap) (l : Layout v) (k : saved s t) :
    ready v z ht t len cap := by
  obtain ⟨lr,cr,f⟩ := l.keep s t k
  refine ⟨?_,lr.trans b.2.1,fun h => cr.trans (b.2.2 h)⟩
  cases ht
  · exact (f z).2.2.1 b.1
  · exact (f z).2.2.2.2 b.1

def extend (v : J) (z : Args) (m : Memory) (n : Nat) :=
  m.writeLE (z.sp+v.vec+16) 8 n

theorem copy (l : Layout v) (run : Call v ht)
    (e : Env v z origin s.mem) (b : Pending v z origin ptr cap off s.mem xs (z.size ht))
    (pc : s.rip=BitVec.ofNat 64 (v.resume ht)) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (rr : live (v.before ht) z s) :
    ReachesRet image (BitVec.ofNat 64 (v.back ht)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ ready v z ht t xs.length cap ∧
      MemFrame s.mem t.mem (work v z origin) ∧
      MemFrame s.mem (extend v z t.mem (xs.length+z.size ht)) (work v z origin) ∧
      Held v z origin ptr cap off (extend v z t.mem (xs.length+z.size ht))
        (xs++outBytes s.mem (z.src ht) (z.size ht)) := by
  have a : Arena.base≤z.src ht ∧ z.src ht+z.size ht≤Arena.base+origin ∧ 8≤z.size ht ∧
      v.back ht<2^47 := by
    cases ht
    · exact ⟨e.fbot,e.ftop,Nat.le_trans l.dim.1 e.fors,l.rets.2.2.1⟩
    · exact ⟨e.hbot,e.htop,e.ht,l.rets.2.2.2.2⟩
  have fit := b.fits
  have bp := b.vec.right b.pool (by omega)
  have lo := e.lo
  have := e.safe
  have := b.first
  have := Append.consts
  refine chain (run s z ptr cap xs.length pc h4 rr e.fixed (by omega) e.safe.1 b.pool.got
    (e.stack (by omega) (by unfold J.frame;omega)) b.vec.head b.vec.pointer b.vec.len) ?_
  rintro t tp ⟨tr,t4,t7,t6,t2,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have pt := b.pool.pass ft (by simp;omega) (by simp;omega)
  have vt := b.pass ft (by simp <;> omega) (by simp;omega) pt
  refine (memcpy t tp (ptr+xs.length) (z.src ht) (z.size ht) (z.sp-8) (v.back ht) t7 t6 t2 t4
    (by omega) (by omega) (by omega) (pt.wr (by omega) (by omega)) (pt.rd a.1 (by omega))
    (by omega) (by omega) a.2.2.2 (by rw [mt,readLE_writeLE_self];omega)
    (by rw [ft.accessible];exact accessible_read_of_write _ (e.stack (by omega) (by omega)))).mono ?_
  rintro u ⟨_,u4,su,mu⟩
  rw [Nat.sub_add_cancel (by omega)] at u4
  have fu : MemFrame t.mem u.mem [(ptr+xs.length,ptr+xs.length+z.size ht)] := by
    rw [mu];exact copy_frame ..
  have q : extend v z u.mem (xs.length+z.size ht)=
      Append.update t.mem (z.sp+v.vec) ptr xs.length (z.src ht) (z.size ht) := by rw [mu];rfl
  obtain ⟨h,g⟩ := Append.commit vt (by omega) (by omega) q
  rw [bytes_frame ft _ _ (by simp;omega)] at h
  exact ⟨u4,tr.pass l su,ft.trans fu (by simp [work];intros;omega),
    ft.trans g (by simp [work,Append.changes];intros;omega),h⟩

end Serialize
end HarnessX86.Process
