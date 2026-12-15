import HarnessX86.PSpace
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

theorem write_ok (h : Real c) (m : Memory) (d : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (same : outBytes m d 64=b.value 64) :
    MemFrame m (writeBack c m d b x tag) [(d,d+64)] ∧
    outBytes (writeBack c m d b x tag) d 64=shape c.n b x tag := by
  rcases h with rfl|rfl|rfl
  · exact store16_ok _ _ _ _ _ ht same
  · exact store24_ok _ _ _ _ _ ht same
  · exact store32_ok _ _ _ _ _ ht same

theorem put (h : Real c) (e : Valid z c s.mem) (hj : j<z.total) (ht : tag<2^32)
    (pc : s.rip=BitVec.ofNat 64 c.tail) (r : Tail c z s j b x tag) (w : Warm c s v) :
    ReachesRet image (BitVec.ofNat 64 (nextPC c z j)) s fun t =>
      Outer c z t (j+1) ∧ Warm c t v ∧ t.mem=writeBack c s.mem (z.atBlock j) b x tag := by
  have lo := e.lo
  have d := e.top
  have hi := e.hi
  have top : z.atBlock j+64≤2^47 := by unfold Batch.atBlock;omega
  have hw : s.mem.accessible z.sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  rcases h with rfl|rfl|rfl
  · refine (put16 s z j b x tag ht pc r hi hw top (e.ne hj) (e.block hj) hj e.countLt).mono ?_
    rintro t ⟨n,g,m⟩
    refine ⟨n,?_,m⟩
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := w hn
    exact ⟨(g 14 (by decide)).trans r14,(g 15 (by decide)).trans r15,
      (g 12 (by decide)).trans r12,(g 13 (by decide)).trans r13⟩
  · refine (put24 s z j b x tag ht pc r hi hw top (e.ne hj) (e.block hj) hj e.countLt).mono ?_
    exact fun _ ⟨n,m⟩ => ⟨n,fun hn => False.elim ((by decide : b24.n≠16) hn),m⟩
  · refine (put32 s z j b x tag ht pc r hi hw top (e.ne hj) (e.block hj) hj e.countLt).mono ?_
    exact fun _ ⟨n,m⟩ => ⟨n,fun hn => False.elim ((by decide : b32.n≠16) hn),m⟩

def Done (c : Code) (z : Batch) (s t : State) (v : List Word) (j : Nat) (bytes : Bytes) :=
  Outer c z t (j+1) ∧ Warm c t v ∧ Book c z t.mem v ∧
  MemFrame s.mem t.mem (c.one z j) ∧ outBytes t.mem (z.atBlock j) 64=bytes

theorem tail (h : Real c) (e : Valid z c s.mem) (hj : j<z.total) (ht : tag<2^32)
    (f : MemFrame s.mem t.mem (c.scratch z.sp)) (a : Book c z s.mem v)
    (pc : t.rip=BitVec.ofNat 64 c.tail) (r : Tail c z t j b x tag) (w : Warm c t v)
    (same : outBytes s.mem (z.atBlock j) 64=b.value 64) :
    ReachesRet image (BitVec.ofNat 64 (nextPC c z j)) t fun u =>
      Done c z s u v j (shape c.n b x tag) := by
  have et := e.localFrame h f
  have g := shrink h f
  have ne := e.ne hj
  refine (put h et hj ht pc r w).mono ?_
  rintro u ⟨ou,wu,m⟩
  obtain ⟨fw,out⟩ := write_ok h t.mem (z.atBlock j) b x tag ht
    ((bytes_frame g _ _ (by simp;omega)).trans same)
  rw [← m] at fw out
  exact ⟨ou,wu,(a.scratch h f).block h et hj fw,g.trans fw (by simp [Code.one]),out⟩

end Sha.Portable
end HarnessX86.Process
