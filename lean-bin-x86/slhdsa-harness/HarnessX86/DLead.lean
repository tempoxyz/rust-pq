import HarnessX86.DDeliver
import HarnessX86.Memset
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

abbrev pushes := [3,12,13,14,15,5]

theorem lead32 (s : State) (sp : Nat) (pc : s.rip=0x20b3b0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+264)) (hs : sp+264≤2^47)
    (hw : s.mem.accessible sp 264 true) :
    ReachesRet image 0x20b40e s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=s.regs 1 ∧ t.regs 2=s.regs 2 ∧
      t.regs 6=s.regs 6 ∧ t.regs 7=s.regs 7 ∧ saved s t ∧
      MemFrame s.mem t.mem [(sp+72,sp+264)] := by
  janus64_run until [0x20b40e]
  refine ⟨by bv_omega,by simp [saved,setRegF],?_⟩
  change MemFrame _ (zeroBlocks s.mem (sp+72) 12) _
  rw [zeroBlocks_ok]
  exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp)

theorem enter64 (s : State) (sp a i n : Nat) (pc : s.rip=0x211600#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+1384))
    (h2 : s.regs 2=BitVec.ofNat 64 a) (h1 : s.regs 1=BitVec.ofNat 64 n)
    (h8 : s.regs 8=BitVec.ofNat 64 i)
    (hi : i+128≤n) (ha : a+n≤2^47) (lo : 0x227db0≤sp-8) (hs : sp+1384≤2^47)
    (hw : s.mem.accessible (sp-8) 1392 true) (hc : HasSet s.mem) :
    ReachesRet image 0x205a10 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+184) ∧
      t.regs 2=512#64 ∧ t.regs 6=0#64 ∧ t.regs 15=BitVec.ofNat 64 i ∧
      t.regs 13=BitVec.ofNat 64 n ∧ t.regs 12=BitVec.ofNat 64 a ∧
      t.regs 14=s.regs 6 ∧ t.regs 3=s.regs 7 ∧
      t.mem=(spill s (sp+1336) pushes).writeLE (sp-8) 8 0x211645 := by
  obtain ⟨g0,g1⟩ := hc
  janus64_run until [0x205a10]
  all_goals try omega
  exact ⟨by bv_omega,by bv_omega,rfl⟩

theorem lead64 (s : State) (sp a i n : Nat) (pc : s.rip=0x211600#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+1384))
    (h2 : s.regs 2=BitVec.ofNat 64 a) (h1 : s.regs 1=BitVec.ofNat 64 n)
    (h8 : s.regs 8=BitVec.ofNat 64 i)
    (hi : i+128≤n) (ha : a+n≤2^47) (lo : 0x227db0≤sp-8) (hs : sp+1384≤2^47)
    (hw : s.mem.accessible (sp-8) 1392 true) (hc : HasSet s.mem) :
    ReachesRet image 0x211645 s fun v =>
      v.regs 4=BitVec.ofNat 64 sp ∧ v.regs 15=BitVec.ofNat 64 i ∧
      v.regs 13=BitVec.ofNat 64 n ∧ v.regs 12=BitVec.ofNat 64 a ∧
      v.regs 14=s.regs 6 ∧ v.regs 3=s.regs 7 ∧
      slots s v.mem (sp+1336) pushes ∧ MemFrame s.mem v.mem [(sp-8,sp+1384)] := by
  refine chain (enter64 s sp a i n pc h4 h2 h1 h8 hi ha lo hs hw hc) ?_
  rintro t tp ⟨t4,t7,t2,t6,t15,t13,t12,t14,t3,mt⟩
  have wt : t.mem.accessible (sp-8) 1392 true := by rw [mt];exact hw
  refine (memset_zero t tp (sp+184) 512 (sp-8) 0x211645 t7 t6 t2 t4 (by omega)
    (accessible_mono _ wt (by omega) (by omega)) (by omega) (by omega) (by decide)
    (by rw [mt,readLE_writeLE_self])
    (accessible_read_of_write _ (accessible_mono _ wt (by omega) (by omega)))).mono ?_
  rintro v ⟨_,v4,g,mv⟩
  have f : MemFrame (spill s (sp+1336) pushes) v.mem [(sp-8,sp+696)] := by
    rw [mv,mt]
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  exact ⟨by rw [v4,Nat.sub_add_cancel (by omega)],g.r15.trans t15,g.r13.trans t13,
    g.r12.trans t12,g.r14.trans t14,g.r3.trans t3,
    (spill_ok s (sp+1336) pushes).frame f (by simp),
    (spill_frame s (sp+1336) pushes).trans f (by simp [pushes];intros;omega)⟩

end Sha
end HarnessX86.Process
