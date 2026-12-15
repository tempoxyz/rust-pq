import HarnessX86.PFinish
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

theorem gather (h : Real c) (pc : s.rip=BitVec.ofNat 64 c.finish) (e : Safe c s.mem z.sp)
    (a : Active c s z.sp i b x v) (args : Args c z s.mem)
    (tr : Tracker c z s.mem j) (st : Stamped c z.sp b s tag) (ht : tag<2^32) :
    ReachesRet image (BitVec.ofNat 64 c.tail) s fun t =>
      Tail c z t j b x tag ∧ Warm c t v ∧ MemFrame s.mem t.mem (c.scratch z.sp) := by
  obtain ⟨h4,_,w,u,h0,_,hu,r⟩ := a
  obtain ⟨⟨k,l,p⟩,p'⟩ := st
  have lo := e.lo
  have hw : s.mem.accessible z.sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  rcases h with rfl|rfl|rfl
  · refine (finish16 s z j u tag b x pc h4 h0 hu r args tr.1 tr.2 k l (p rfl) ht e.hi hw).mono ?_
    rintro t ⟨q,g,m⟩
    refine ⟨q,?_,by rw [m];exact MemFrame.refl _ _⟩
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := w hn
    exact ⟨(g 14 (by decide)).trans r14,(g 15 (by decide)).trans r15,
      (g 12 (by decide)).trans r12,(g 13 (by decide)).trans r13⟩
  · refine (finish24 s z j u tag b x pc h4 h0 hu r args tr.1 tr.2 k l (p' (by decide)) ht e.hi hw).mono ?_
    rintro t ⟨q,m⟩
    refine ⟨q,fun hn => False.elim ((by decide : b24.n≠16) hn),?_⟩
    rw [m]
    iterate 1 apply memFrame_write_in _ _ _ _ (by simp [Code.scratch,Code.low,b24] <;> intros <;> omega)
    exact MemFrame.refl _ _
  · refine (finish32 s z j u tag b x pc h4 h0 hu r args tr.1 tr.2 k l (p' (by decide)) ht e.hi hw).mono ?_
    rintro t ⟨q,m⟩
    refine ⟨q,fun hn => False.elim ((by decide : b32.n≠16) hn),?_⟩
    rw [m]
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp [Code.scratch,Code.low,b32] <;> intros <;> omega)
    exact MemFrame.refl _ _

def advanced (v : List Word) (n : Nat) (b : Span) (msg : Bytes) (i stop : Nat) :=
  b.part 0 18 ++ Spec.toByte (stop-1) 4 ++
    walk v n (b.part 0 18) (b.part (22+n) (42-n)) msg i (stop-i) ++
    b.part (22+n) (42-n)

theorem steps (h : Real c) (e : Valid z c s.mem) (hj : j<z.total) (init : Book c z s.mem v)
    (pc : t.rip=BitVec.ofNat 64 c.inner) (f : MemFrame s.mem t.mem (c.scratch z.sp))
    (tr : Tracker c z t.mem j) (fixed : Fixed c t.mem z.sp b stop)
    (a : Active c t z.sp i b x v) (same : outBytes s.mem (z.atBlock j) 64=b.value 64)
    (hi : i<stop) (hs : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (nextPC c z j)) t fun u =>
      Done c z s u v j (advanced v c.n b (x.value c.n) i stop) := by
  have et := e.localFrame h f
  have bt := init.scratch h f
  refine chain (inner h et.toSafe fixed bt.key hs 0 (stop-i) (by omega) (by omega) pc a
    (x.value c.n) i rfl rfl) ?_
  rintro u up ⟨g,k,y,r,vy⟩
  have fg := f.trans (from_hot h g) (rs'':=c.scratch z.sp) (fun _ _ o => ⟨o,o⟩)
  have ht : revBytesNat 4 (stop-1)<2^32 := rev_bound _ _
  refine chain (gather h up (et.toSafe.hot g) r (init.scratch h fg).args (tr.hot h g) k ht) ?_
  rintro w wp ⟨ready,ww,gw⟩
  have fw := fg.trans gw (rs'':=c.scratch z.sp) (fun _ _ o => ⟨o,o⟩)
  refine (tail h e hj ht fw init wp ready ww same).mono ?_
  intro p q
  rw [shape,leBytes_rev,vy] at q
  exact q

end Sha.Portable
end HarnessX86.Process
