import HarnessX86.LRoot
import HarnessX86.LPublish
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def callWrites (r : Shape) (z : Args) (off : Nat) := (z.d,z.d+r.n)::inner r z off

/-- The complete linked Algorithm 11 routine, for arbitrary signature bytes,
    including digit allocation, the two authentication orders and return. -/
theorem correct (h : Real r) (hp : Params p r) (ht : p.hp=z.hp) (e : Inputs r z s.mem pk off a)
    (pc : s.rip=BitVec.ofNat 64 r.pc) (gs : In r s z a) (ret : Nat)
    (ra : s.mem.readLE (z.sp+r.frame-8) 8=ret) (hr : ret<2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+r.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem (callWrites r z off) ∧ (∃ last, off≤last ∧ last≤off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem z.d r.n=Spec.xmssPkFromSig p z.kp (outBytes s.mem z.sig (r.sigLen z))
        (outBytes s.mem a r.n) pk z.address := by
  have l := layout h
  have lo := e.env.lo
  have hi := e.env.hi
  have dst := e.env.dst
  have fr := l.dist
  obtain ⟨bot,_,ce⟩ := bounds
  obtain ⟨pub,quit⟩ := finish h
  refine chain (compute h hp ht e pc gs) ?_
  rintro t tp ⟨t4,td,st,ft,⟨last,lb,ub,pool⟩,out⟩
  refine chain (pub t z.sp z.d tp t4 e.env.align (by omega) e.env.top
    ((ft.accessible _ _ _).trans (e.env.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans e.env.write) td) ?_
  rintro u up ⟨u4,fu,vu⟩
  have f := ft.trans fu (rs'' := callWrites r z off) (by simp [callWrites,inner];intros;omega)
  refine (quit s u z.sp ret up u4 (by omega) hr
    ((f.accessible _ _ _).trans (e.env.wr (by omega) (by omega)))
    (slots.frame st fu (by simp [Recovery.pushes];omega))
    ((f.readLE _ _ (by simp [callWrites,inner];omega)).trans ra)).mono ?_
  rintro w ⟨w4,sw,mw⟩
  rw [mw]
  exact ⟨w4,sw,f,⟨last,lb,ub,pool.pass fu (by simp;omega) (by simp;omega)⟩,vu.trans out⟩

theorem params0 : Params Spec.sha2_128s l16 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
theorem params1 : Params Spec.sha2_128f l16 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
theorem params2 : Params Spec.sha2_192s l24 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
theorem params3 : Params Spec.sha2_192f l24 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
theorem params4 : Params Spec.sha2_256s l32 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
theorem params5 : Params Spec.sha2_256f l32 := ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

end Sha.Recover
end HarnessX86.Process
