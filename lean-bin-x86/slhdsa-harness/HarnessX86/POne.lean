import HarnessX86.PProcess
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

def msg (bs : Bytes) (n : Nat) := (bs.drop 22).take n

/-- A block retains its first eighteen bytes and everything beyond
its payload. Empty step ranges leave every byte unchanged. -/
def transform (v : List Word) (n : Nat) (bs : Bytes) (start stop : Nat) : Bytes :=
  if start<stop then
    bs.take 18 ++ Spec.toByte (stop-1) 4 ++
      walk v n (bs.take 18) (bs.drop (22+n)) (msg bs n) start (stop-start) ++ bs.drop (22+n)
  else bs

theorem transform_advanced (v : List Word) (b : Span) (i stop n : Nat) (h : i<stop) (hn : n≤42) :
    transform v n (b.value 64) i stop = advanced v n b ((payload b).value n) i stop := by
  unfold transform advanced msg
  rw [ite_eq_left h,payload_val]
  have p0 : (b.value 64).take 18=b.part 0 18 := (out_take _ _ _ _ (by decide : 18≤64)).symm
  have p1 : ((b.value 64).drop 22).take n=b.part 22 n := by
    change ((outBytes b.mem b.ptr 64).drop 22).take n=_
    rw [← out_drop _ _ 22 64 (by decide),← out_take _ _ n _ hn];rfl
  have p2 : (b.value 64).drop (22+n)=b.part (22+n) (42-n) := by
    change (outBytes b.mem b.ptr 64).drop (22+n)=_
    rw [← out_drop _ _ (22+n) 64 (by omega),show 64-(22+n)=42-n by omega];rfl
  rw [p0,p1,p2]

theorem block (h : Real c) (e : Valid z c s.mem) (hj : j<z.total)
    (pc : s.rip=BitVec.ofNat 64 c.outer) (r : Outer c z s j)
    (g : Book c z s.mem v) (w : Warm c s v)
    (fa : s.mem.readLE (z.first+4*j) 4=start)
    (la : s.mem.readLE (z.last+4*j) 4=stop) :
    ReachesRet image (BitVec.ofNat 64 (nextPC c z j)) s fun u =>
      Done c z s u v j (transform v c.n (outBytes s.mem (z.atBlock j) 64) start stop) := by
  refine chain (readBlock h e hj pc r g.args w fa la) ?_
  rintro t tp ⟨q,wt,f⟩
  have startLt : start<2^32 := by rw [← fa];exact readLE_lt _ _ _
  have stopLt : stop<2^32 := by rw [← la];exact readLE_lt _ _ _
  have small : c.n≤42 := by rcases h.compressor.sizes with he|he|he <;> omega
  have et := e.localFrame h f
  have ne := e.ne hj
  have same : outBytes s.mem (z.atBlock j) 64=(rawBlock t.mem z j).value 64 :=
    (bytes_frame (shrink h f) _ _ (by simp;omega)).symm
  by_cases lt : start<stop
  · rw [ite_eq_left lt] at tp
    refine chain (launch h et hj tp q wt startLt) ?_
    rintro u up ⟨fu,tr,fixed,a⟩
    refine (steps h e hj g up (f.trans fu (fun _ _ o => ⟨o,o⟩)) tr fixed a same lt stopLt).mono ?_
    intro y hy
    rw [same,transform_advanced _ _ _ _ _ lt small]
    exact hy
  · rw [ite_eq_right lt] at tp
    refine chain (skipped h et hj tp q wt (g.scratch h f).args) ?_
    rintro u up ⟨tu,wu,fu⟩
    have tag := (rawBlock t.mem z j).bound4 18
    refine (tail h e hj tag (f.trans fu (fun _ _ o => ⟨o,o⟩)) g up tu wu same).mono ?_
    intro y hy
    rw [shape_start _ _ small,← same] at hy
    rw [transform,ite_eq_right lt]
    exact hy

end Sha.Portable
end HarnessX86.Process
