import HarnessX86.VInit
import HarnessX86.VPath
import HarnessX86.VNarrow
import HarnessX86.VWide24
import HarnessX86.VWide32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

structure Tail (v : V) : Prop where
  beginHT : Begin v
  route : Route v
  test : Test v
  close : Return v
  keep : ∀ {s t : State} {w n T L : Nat}, given v s w n T L → saved s t → given v t w n T L

theorem tail16 : Tail v16 := by
  refine ⟨begin16,route16,test16,return16,?_⟩
  rintro s t w n T L ⟨x,k,r,l⟩ h
  exact ⟨h.r13.trans x,h.r15.trans k,h.r5.trans r,h.r3.trans l⟩
theorem tail24 : Tail v24 := by
  refine ⟨begin24,route24,test24,return24,?_⟩
  rintro s t w n T L ⟨x,k,r,l⟩ h
  exact ⟨h.r13.trans x,h.r15.trans k,h.r5.trans r,h.r3.trans l⟩
theorem tail32 : Tail v32 := by
  refine ⟨begin32,route32,test32,return32,?_⟩
  rintro s t w n T L ⟨x,k,r,l⟩ h
  exact ⟨h.r3.trans x,h.r15.trans k,h.r5.trans r,h.r12.trans l⟩

/-- Linked Algorithm 13 through the final comparison, including early
mismatch exits in the 192- and 256-bit builds. -/
theorem Tail.ht (c : Tail v) (pr : Profile v p) (e : Area v sp s.mem)
    (r : Static v sp p s.mem) (pool : Pool s.mem off) (budget : off+3072*p.d ≤ limit)
    (pc : s.rip = BitVec.ofNat 64 v.ft) (s4 : s.regs 4 = BitVec.ofNat 64 (sp-32))
    (w : given v s p.xmssSigBytes p.forsSigBytes T L) (ht : T < 2^64) (hl : L < 2^32) :
    ReachesRet image (BitVec.ofNat 64 v.ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem (paths v sp) ∧
      answer t (Spec.htVerify p (outBytes s.mem (sp+v.node) v.n) (outBytes s.mem (v.ht p) (v.total p))
        (outBytes s.mem seed v.n) T L (root v s.mem sp)) := by
  have lo := e.lo
  have d := pr.valid.d_ge
  have wr := e.wr (a:=sp) (n:=v.frame) (by omega) (by omega)
  refine chain (c.beginHT s sp _ _ _ _ _ pc s4 w (by omega) e.hi wr r.d (by omega) pr.valid.d_le) ?_
  rintro t tp ⟨tw,mt⟩
  have a : AtLayer v p t sp 0 (outBytes s.mem (sp+v.node) v.n,T,L) :=
    ⟨by rw [Nat.zero_mul];exact tw,by rw [mt],ht,hl⟩
  refine chain (c.route.walkAll pr (by rw [mt];exact e) (by rw [mt];exact r)
    (by rw [mt];exact pool : Pool t.mem off) budget tp a p.d (Nat.le_refl _)) ?_
  rintro u up ⟨hu,fu,_⟩
  simp only [ite_true] at up
  rw [mt] at fu hu
  refine (c.test u sp up hu.regs.1 e.hi ((fu.accessible _ _ _).trans wr)).mono ?_
  rintro y ⟨y4,my,byy⟩
  refine ⟨y4,by rw [my];exact fu,?_⟩
  have rr : root v u.mem sp = root v s.mem sp := by
    unfold root
    rw [bytes_frame fu _ _ (c.route.sep sp lo).2.2.2.2.2]
  rw [eqRoot,rr,hu.node,walk_eq] at byy
  exact byy

end Verify
end HarnessX86.Process
