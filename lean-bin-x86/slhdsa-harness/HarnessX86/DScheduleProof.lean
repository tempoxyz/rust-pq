import HarnessX86.DRead
import HarnessX86.DLead
import HarnessX86.DSites1
import HarnessX86.DScheduleLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem done32 (s : State) (sp ret : Nat) (pc : s.rip=0x20b5e8#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hi : sp+272≤2^47)
    (hr : ret<2^47) (ra : s.mem.readLE (sp+264) 8=ret)
    (hw : s.mem.accessible (sp+264) 8 true) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp+272) ∧ t.regs 0=s.regs 0 ∧ saved s t ∧ t.mem=s.mem := by
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega

/-- The shared, out-of-line SHA-256 schedule, including all slice checks. -/
theorem schedule32 (s : State) (sp d a i n ret : Nat) (pc : s.rip=0x20b3b0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+264)) (h7 : s.regs 7=BitVec.ofNat 64 d)
    (h6 : s.regs 6=BitVec.ofNat 64 a) (h2 : s.regs 2=BitVec.ofNat 64 n)
    (h1 : s.regs 1=BitVec.ofNat 64 i) (hi : i+64≤n) (ha : a+n≤2^47)
    (lo : 0x227db0≤sp-8) (hs : sp+272≤2^47) (hd : d+256≤2^47)
    (nd : sp+272≤d ∨ d+256≤sp-8) (na : sp+272≤a+i ∨ a+i+64≤sp-8)
    (hw : s.mem.accessible (sp-8) 280 true) (wd : s.mem.accessible d 256 true)
    (rs : s.mem.accessible (a+i) 64 false) (hc : HasCopy s.mem)
    (hr : ret<2^47) (ra : s.mem.readLE (sp+264) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun z =>
      z.regs 4=BitVec.ofNat 64 (sp+272) ∧ z.regs 0=BitVec.ofNat 64 d ∧ saved s z ∧
      MemFrame s.mem z.mem [(sp-8,sp+264),(d,d+256)] ∧
      Bank z.mem d (Spec.SHA256.schedule (outBytes s.mem (a+i) 64)) := by
  refine chain (lead32 s sp pc h4 (by omega) (accessible_mono _ hw (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t1,t2,t6,t7,st,f⟩
  refine chain (flip32 t sp a i n tp t4 (t6.trans h6) (t1.trans h1) (t2.trans h2)
    hi ha (by omega) (by omega) ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((f.accessible _ _ _).trans rs)) ?_
  rintro u up ⟨u4,tu,u7,u0,g,b⟩
  rw [bytes_frame f _ _ (by simp;omega)] at b
  have fg : MemFrame s.mem u.mem [(sp+8,sp+264)] :=
    f.trans g (by simp;intros;omega)
  refine chain (step20b590.correct (sp:=sp) (by rfl) (by omega) up u4 u0
    ((fg.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) b) ?_
  rintro v vp ⟨v4,_,k,h,cv⟩
  have vf := fg.trans h (rs'':=[(sp+8,sp+264)]) (by simp;intros;omega)
  have uv : saved u v := ⟨k 3 (by decide),k 5 (by decide),k 12 (by decide),k 13 (by decide),
    k 14 (by decide),k 15 (by decide)⟩
  refine chain (deliver32 v sp d vp v4 ((k 7 (by decide)).trans (u7.trans (t7.trans h7))) lo
    (by omega) ((vf.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    (hc.frame vf (by simp;omega)) hd (by omega) ((vf.accessible _ _ _).trans wd) cv) ?_
  rintro w wp ⟨w4,w0,vw,r,bw⟩
  have wf := vf.trans r (rs'':=[(sp-8,sp+264),(d,d+256)]) (by simp;intros;omega)
  refine (done32 w sp ret wp w4 hs hr ((wf.readLE _ _ (by simp;omega)).trans ra)
    ((wf.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))).mono ?_
  rintro z ⟨z4,z0,wz,m⟩
  exact ⟨z4,z0.trans w0,st.trans (tu.trans (uv.trans (vw.trans wz))),by rw [m];exact wf,by rw [m];exact bw⟩

/-- The inlined 80-word schedule at the front of SHA-512 compression. -/
theorem schedule64 (s : State) (sp a i n : Nat) (pc : s.rip=0x211600#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+1384))
    (h2 : s.regs 2=BitVec.ofNat 64 a) (h1 : s.regs 1=BitVec.ofNat 64 n)
    (h8 : s.regs 8=BitVec.ofNat 64 i) (hi : i+128≤n) (ha : a+n≤2^47)
    (lo : 0x227db0≤sp-8) (hs : sp+1384≤2^47)
    (na : sp+1384≤a+i ∨ a+i+128≤sp-8)
    (hw : s.mem.accessible (sp-8) 1392 true) (rs : s.mem.accessible (a+i) 128 false)
    (hc : HasCopy s.mem) (hz : HasSet s.mem) :
    ReachesRet image 0x21186b s fun w =>
      w.regs 4=BitVec.ofNat 64 sp ∧ w.regs 14=s.regs 6 ∧ w.regs 3=s.regs 7 ∧
      slots s w.mem (sp+1336) pushes ∧ MemFrame s.mem w.mem [(sp-8,sp+1384)] ∧
      Bank w.mem (sp+696) (Spec.SHA512.schedule (outBytes s.mem (a+i) 128)) := by
  refine chain (lead64 s sp a i n pc h4 h2 h1 h8 hi ha lo hs hw hz) ?_
  rintro t tp ⟨t4,t15,t13,t12,t14,t3,sl,f⟩
  refine chain (flip64 t sp a i n tp t4 t12 t15 t13 hi ha (by omega) (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((f.accessible _ _ _).trans rs)) ?_
  rintro u up ⟨u4,tu,u0,g,b⟩
  rw [bytes_frame f _ _ (by simp;omega)] at b
  have fg := f.trans g (rs'':=[(sp-8,sp+1384)]) (by simp;intros;omega)
  refine chain (step211800.correct (sp:=sp) (by rfl) (by omega) up u4 u0
    ((fg.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) b) ?_
  rintro v vp ⟨v4,_,k,h,cv⟩
  have vf := fg.trans h (rs'':=[(sp-8,sp+1384)]) (by simp;intros;omega)
  refine (deliver64 v sp vp v4 lo (by omega)
    ((vf.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    (hc.frame vf (by simp;omega)) cv).mono ?_
  rintro w ⟨w4,_,vw,r,bw⟩
  exact ⟨w4,vw.r14.trans ((k 14 (by decide)).trans (tu.r14.trans t14)),
    vw.r3.trans ((k 3 (by decide)).trans (tu.r3.trans t3)),
    ((sl.frame g (by simp [pushes])).frame h (by simp [pushes])).frame r (by simp [pushes]),
    vf.trans r (by simp;intros;omega),bw⟩

end Sha
end HarnessX86.Process
