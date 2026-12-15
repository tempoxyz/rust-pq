import HarnessX86.FRun
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

/-- Algorithm 17 at the three linked SHAKE entry points. The caller supplies
arbitrary signature bytes, not a precomputed path or a valid signature. -/
theorem Code.correct (c : Code f) (e : Inputs f z s.mem off) (pc : s.rip = BitVec.ofNat 64 f.pc)
    (w : In f z s) (prof : Profile f p z) (small : endPos f z.k < 128) (al : endPos f z.k % 8 = 0)
    (ret : Nat) (ra : s.mem.readLE (z.sp+f.frame-8) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (z.sp+f.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem (changed f z.sp z.d off) ∧ spent t.mem off ∧
      outBytes t.mem z.d f.n = Spec.forsPkFromSig p (outBytes s.mem z.sig z.len)
        (outBytes s.mem z.md z.bytes) (outBytes s.mem z.seed f.n) z.address := by
  have lo := e.space.lo
  have hi := e.space.hi
  have dst := e.dst
  have fr : f.frame = f.acc+264 := rfl
  obtain ⟨_,_,bot⟩ := BaseB.bot
  refine chain (c.evaluate e pc w prof small al) ?_
  rintro t tp ⟨t4,td,out,⟨last,lb,ub,pool⟩,st,ft⟩
  refine chain (c.send t z.sp z.d tp t4 e.space.align (by omega) e.high
    ((ft.accessible _ _ _).trans (e.space.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans e.write) td) ?_
  rintro u up ⟨u4,mu⟩
  have fu : MemFrame t.mem u.mem [(z.d,z.d+f.n)] := by rw [mu];exact copy_frame ..
  have fm := ft.trans fu (rs'' := changed f z.sp z.d off) (by simp [changed,stack];intros;omega)
  refine (c.ret s u z.sp ret up u4 (by omega) hr
    ((fm.accessible _ _ _).trans (e.space.wr (by omega) (by omega)))
    (slots.frame st fu (by simp [pushes];omega))
    ((fm.readLE _ _ (by simp [changed,stack];omega)).trans ra)).mono ?_
  rintro v ⟨v4,sv,mv⟩
  rw [mv]
  exact ⟨v4,sv,fm,⟨last,lb,ub,pool.pass fu (by simp;omega) (by simp;omega)⟩,
    by rw [mu,copy_out];exact out⟩

end Forest
end HarnessX86.Process
