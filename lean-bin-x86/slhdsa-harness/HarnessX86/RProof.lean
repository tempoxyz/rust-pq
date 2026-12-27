import HarnessX86.RCompute
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

open Arena

/-- The linked XMSS verification subroutine, including the digit allocator,
the WOTS+ recovery and every authentication path branch, through RET. -/
theorem Code.correct (c : Code r) (p : Spec.Params) (prof : Profile r p) (ht : p.hp = z.hp)
    (e : Inputs r z s.mem off a) (pc : s.rip = BitVec.ofNat 64 r.pc) (h : In r s z a)
    (ret : Nat) (ra : s.mem.readLE (z.sp+r.frame-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp+r.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem (callWrites r z.sp z.d off) ∧
      (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem z.d r.n = Spec.xmssPkFromSig p z.kp (outBytes s.mem z.sig (r.sigLen z.hp))
        (outBytes s.mem a r.n) (outBytes s.mem z.seed r.n) z.address := by
  have lo := e.space.lo
  have hi := e.space.hi
  have dst := e.dst
  have fr : r.frame = r.acc+264 := rfl
  obtain ⟨_,got,bot⟩ := codeLo
  refine chain (c.compute p prof ht e pc h) ?_
  rintro t tp ⟨t4,td,st,ft,⟨last,lb,ub,pool⟩,out⟩
  refine chain (c.publish t z.sp z.d tp t4 e.space.align (by omega) e.top
    ((ft.accessible _ _ _).trans (e.space.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans e.write) td) ?_
  rintro u up ⟨u4,mu⟩
  have fu : MemFrame t.mem u.mem [(z.d,z.d+r.n)] := by rw [mu];exact copy_frame ..
  have f := ft.trans fu (rs'' := callWrites r z.sp z.d off) (by simp [callWrites,inner];intros;omega)
  refine (c.quit s u z.sp ret up u4 (by omega) hr
    ((f.accessible _ _ _).trans (e.space.wr (by omega) (by omega)))
    (slots.frame st fu (by simp [pushes];omega))
    ((f.readLE _ _ (by simp [callWrites,inner];omega)).trans ra)).mono ?_
  rintro w ⟨w4,sw,mw⟩
  rw [mw]
  exact ⟨w4,sw,f,⟨last,lb,ub,pool.pass fu (by simp;omega) (by simp;omega)⟩,
    by rw [mu,copy_out];exact out⟩

end Recovery
end HarnessX86.Process
