import HarnessX86.FPad
import HarnessX86.FAbsorb
import HarnessX86.FPull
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

structure HashCode (f : F) (l : Lane) : Prop extends Engine f l where
  same : f.n=16 → l.second=l.pad
  clear : Clear l.second l.pad f.n f.acc f.tmp
  padding : Finalize f l
  target : 0x21a3c0+1382 ≤ l.perm ∧ l.perm < 2^47
  read : Extract l.perm f.up 15 f.tmp f.aa f.n f.acc

theorem hashf16L : HashCode f16 f16L :=
  ⟨enginef16L,by decide,clrf16L,padf16L,by decide,getf16L⟩
theorem hashf16R : HashCode f16 f16R :=
  ⟨enginef16R,by decide,clrf16R,padf16R,by decide,getf16R⟩
theorem hashf24L : HashCode f24 f24L :=
  ⟨enginef24L,by decide,clrf24L,padf24L,by decide,getf24L⟩
theorem hashf24R : HashCode f24 f24R :=
  ⟨enginef24R,by decide,clrf24R,padf24R,by decide,getf24R⟩
theorem hashf32L : HashCode f32 f32L :=
  ⟨enginef32L,by decide,clrf32L,padf32L,by decide,getf32L⟩
theorem hashf32R : HashCode f32 f32R :=
  ⟨enginef32R,by decide,clrf32R,padf32R,by decide,getf32R⟩

theorem HashCode.squeeze (b : HashCode f l) (e : Space f z s.mem) (c : Core f z s)
    (pc : s.rip = BitVec.ofNat 64 l.second) (pos : s.mem.readLE (z.sp+f.aa+200) 8 = finishAt f) :
    ReachesRet image (BitVec.ofNat 64 f.up) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem (hashAreas f z.sp) ∧
      outBytes t.mem (z.sp+f.tmp) f.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (z.sp+f.aa))) 0 f.n := by
  have g := b.layout
  have lo := e.lo
  have hi := e.hi
  have n := g.size
  have hit := g.between
  have top := g.above
  have fr : f.frame = f.acc+264 := rfl
  have fit : finishAt f < 136 := by unfold finishAt;omega
  have bot : 0x230000 ≤ bssEnd := by decide
  have cl : ReachesRet image (BitVec.ofNat 64 l.pad) s fun t =>
      t.regs = s.regs ∧ MemFrame s.mem t.mem [(z.sp+f.tmp,z.sp+f.tmp+f.n)] ∧
      sponge t.mem (z.sp+f.aa) = sponge s.mem (z.sp+f.aa) := by
    rcases g.tmp.2 with same|apart
    · exact ReachesRet.done (by rw [← b.same same.1,pc]) ⟨rfl,MemFrame.refl _ _,rfl⟩
    · refine (b.clear s z.sp pc c.stack e.align (by omega) (e.wr (by omega) (by omega))).mono ?_
      rintro t ⟨tr,ft⟩
      exact ⟨tr,ft,sponge_frame ft _ (by simp;omega)⟩
  refine bind cl ?_
  rintro t tp rt ⟨tr,ft,eq⟩
  have pt : t.mem.readLE (z.sp+f.aa+200) 8 = finishAt f := (congrArg Prod.snd eq).trans pos
  have tt := e.const.frame ft rt (by simp;omega)
  refine chain (b.padding t z.sp tp (by rw [tr,c.stack]) (by rw [tr,c.ar]) (by omega) (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) pt) ?_
  rintro u up ⟨u4,u7,su,mu⟩
  refine chain (pad_call t u z.sp (z.sp+f.aa) (finishAt f) l.perm up u4 u7 mu b.target.2
    (Or.inr b.target.1) (by omega) (by omega) (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) tt.data fit pt) ?_
  rintro v vp ⟨v4,sv,fv,vv⟩
  have kv : Stream.Keep 15 s v := by
    have kt : Stream.Keep 15 s t := by intro i _ _;rw [tr]
    exact kt.trans (Stream.keepOfSaved (su.trans sv) (v4.trans c.stack.symm |>.trans (congrFun tr 4).symm))
  have f0 := ft.trans fv (rs'' := hashAreas f z.sp) (by simp [hashAreas,block];intros;omega)
  refine (b.read v z.sp vp v4 (by omega) ((f0.accessible _ _ _).trans (e.wr (by omega) (by omega)))).mono ?_
  rintro w ⟨kw,fw,ow⟩
  refine ⟨kv.trans kw,f0.trans fw (by simp [hashAreas,block];intros;omega),?_⟩
  rw [ow,← eq,← vv,squeeze_get _ _ _ _ (by omega)] <;> rfl

end Forest
end HarnessX86.Process
