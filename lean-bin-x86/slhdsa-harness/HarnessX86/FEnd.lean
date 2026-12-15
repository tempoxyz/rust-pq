import HarnessX86.FSeal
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

structure EndCode (f : F) : Prop where
  layout : Layout f
  copy : FinishCopy f
  clear : Clear f.dupl f.pad f.n f.acc f.bb
  pad : FinishPad f
  get : Extract f.perm f.emit 14 f.result f.aa f.n f.acc
  ret : f.dupl < 2^47
  stop : 0x21a3c0+1382 ≤ f.perm ∧ f.perm < 2^47
  place : f.aa+208 ≤ f.d ∧ f.d+8 ≤ f.bb

theorem end16 : EndCode f16 := ⟨layout16,fc16,ft16,fp16,finalGet16,by decide,by decide,by decide⟩
theorem end24 : EndCode f24 := ⟨layout24,fc24,ft24,fp24,finalGet24,by decide,by decide,by decide⟩
theorem end32 : EndCode f32 := ⟨layout32,fc32,ft32,fp32,finalGet32,by decide,by decide,by decide⟩

theorem EndCode.run (b : EndCode f) (e : Space f z s.mem) (pc : s.rip = BitVec.ofNat 64 f.finish)
    (r4 : s.regs 4 = BitVec.ofNat 64 z.sp) (d : s.mem.readLE (z.sp+f.d) 8 = z.d)
    (atPos : s.mem.readLE (z.sp+f.acc+200) 8 = pos) (lt : pos < 128) (al : pos%8=0) :
    ReachesRet image (BitVec.ofNat 64 f.emit) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ t.mem.readLE (z.sp+f.d) 8 = z.d ∧
      MemFrame s.mem t.mem (block f z.sp) ∧
      outBytes t.mem (z.sp+f.result) f.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (z.sp+f.acc))) 0 f.n := by
  have g := b.layout
  have := g.size
  have := g.above
  have := g.between
  have := b.place
  have := e.lo
  have := e.hi
  have fr : f.frame=f.acc+264 := rfl
  have bot : 0x230000 ≤ bssEnd := by decide
  refine bind (b.copy s z.sp pc r4 (by omega) (by omega) (e.wr (by omega) (by omega)) e.const.copy) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,mt⟩
  refine bind (copy_call s t z.sp (z.sp+f.aa) (z.sp+f.acc) f.dupl tp t4 t7 t6 t2 mt (by omega) (by omega)
    b.ret (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))) ?_
  rintro u up ru ⟨u4,_,fu,vu⟩
  refine bind (b.clear u z.sp up u4 e.align (by omega)
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega)))) ?_
  rintro v vp rv ⟨regs,fv⟩
  have f1 := fu.trans fv (rs'' := block f z.sp) (by simp [block];intros;omega)
  have ve := e.lane g f1 (rv.trans (ru.trans rt))
  have eq := (sponge_frame fv (z.sp+f.aa) (by simp;omega)).trans vu
  have posv : v.mem.readLE (z.sp+f.aa+200) 8 = pos := (congrArg Prod.snd eq).trans atPos
  refine chain (b.pad v z.sp pos vp (by rw [regs,u4]) (by omega) (by omega) (ve.wr (by omega) (by omega))
    posv lt al) ?_
  rintro w wp ⟨w4,w7,mw⟩
  refine chain (pad_call v w z.sp (z.sp+f.aa) pos f.perm wp w4 w7 mw b.stop.2 (.inr b.stop.1)
    (by omega) (by omega) (by omega) (ve.wr (by omega) (by omega))
    (ve.wr (by omega) (by omega)) ve.const.data (by omega) posv) ?_
  rintro t1 p1 ⟨p4,_,ft,out⟩
  have f2 := f1.trans ft (rs'' := block f z.sp) (by simp [block];intros;omega)
  refine (b.get t1 z.sp p1 p4 (by omega) ((f2.accessible _ _ _).trans (e.wr (by omega) (by omega)))).mono ?_
  rintro t2 ⟨k,f3,emit⟩
  have f4 := f2.trans f3 (rs'' := block f z.sp)
    (by unfold F.result;split <;> simp [block] <;> intros <;> omega)
  refine ⟨(k 4 (by decide) (by decide)).trans p4,(f4.readLE _ _ (by simp [block];omega)).trans d,f4,?_⟩
  rw [emit,← eq,← out,squeeze_get _ _ _ _ (by omega)] <;> rfl

end Forest
end HarnessX86.Process
