import HarnessX86.BExtend
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

def slice (x b a : Nat) := (x >>> (b-a)) % 2^a

theorem trunc (x b a : Nat) (h : b < a+8) (lo : a ≤ b) (hi : a ≤ 14) :
    ((x%2^32) >>> (b-a)) % 2^a = slice x b a := by
  unfold slice
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
  have hz : 2^32 = 2^(b-a)*2^(32-(b-a)) := by rw [← Nat.pow_add];congr 1;omega
  rw [hz,Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

def StateAt (q : Site) (z : Args) (t : State) (md : Bytes) (origin j b x : Nat) (ds : List Nat) :=
  ∃ ptr cap off, Head q z t ds.length j b (x%2^32) ptr ∧
    Storage q z t.mem origin ptr cap off ds ∧ Live q z t.mem md origin off

theorem Code.append (c : Code q) (e : Live q z s.mem md origin off)
    (v : Storage q z s.mem origin ptr cap off ds)
    (pc : s.rip = BitVec.ofNat 64 q.take) (w : Full q z s ds.length j b (x%2^32) ptr)
    (lo : z.a ≤ b) (ub : b < z.a+8) (hi : ds.length < z.k) :
    ReachesRet image (BitVec.ofNat 64 (if ds.length+1=z.k then q.done else q.head)) s fun t =>
      StateAt q z t md origin j (b-z.a) x (ds++[slice x b z.a]) ∧ MemFrame s.mem t.mem (area q z.sp origin) := by
  have ba := e.valid.a.2
  have bk := e.valid.k.2
  have top := e.top
  have fits := c.layout.d
  have low := e.lo
  have y : (x%2^32) >>> (b-z.a) < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.mod_lt _ (by decide))
  refine chain (c.shr s z ds.length j b _ ptr cap pc w ba lo ub (Nat.mod_lt _ (by decide)) v.vec.fits
    v.reserve.capped (by omega)
    (accessible_read_of_write _ (accessible_mono _ (e.vec c.layout) (by omega) (by omega))) v.vec.count) ?_
  rintro t tp ⟨wt,mt⟩
  refine chain (c.available (s:=t) (md:=md) (off:=off) (origin:=origin) (cap:=cap)
    (by rw [mt];exact e) (by rw [mt];exact v) (by omega) tp wt) ?_
  rintro u up ⟨p,k,o,wu,vu,eu,fit,fu⟩
  have b0 := vu.vec.right eu.pool (by omega)
  refine (c.store u z ds.length j (b-z.a) (x%2^32) p _ up wu eu.spill hi bk ba y (by omega)
    top (by omega) eu.wr (eu.pool.wr (by omega) (by omega))).mono ?_
  rintro a ⟨wa,ma⟩
  rw [trunc _ _ _ ub lo ba] at ma
  have hx : slice x b z.a < 2^32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨va,pa,fa⟩ := vu.push eu.pool low fit hx
  rw [← ma] at va pa fa
  rw [mt] at fu
  exact ⟨⟨p,k,o,by simp only [List.length_append,List.length_cons,List.length_nil];exact wa,
    va,eu.pass c.layout fa vu.reserve.lo pa⟩,fu.trans fa (fun _ _ h => ⟨h,h⟩)⟩

end BaseB
end HarnessX86.Process
