import HarnessX86.DMath
import HarnessX86.Memcpy
import HarnessX86.Shared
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

/-- Pass a whole word array through the linked memcpy and its stack return. -/
theorem moveBank {w : Nat} {ws : List (BitVec w)}
    (s t : State) (sp d a len ret : Nat) (pc : t.rip = 0x205990#64)
    (r4 : t.regs 4=BitVec.ofNat 64 (sp-8)) (r7 : t.regs 7=BitVec.ofNat 64 d)
    (r6 : t.regs 6=BitVec.ofNat 64 a) (r2 : t.regs 2=BitVec.ofNat 64 len)
    (mt : t.mem = s.mem.writeLE (sp-8) 8 ret)
    (lo : 8 ≤ sp) (hs : sp ≤ 2^47) (hr : ret<2^47)
    (hd : d+len≤2^47) (ha : a+len≤2^47)
    (na : sp≤a ∨ a+len≤sp-8) (nd : sp≤d ∨ d+len≤sp-8)
    (ne : d+len≤a ∨ a+len≤d)
    (wd : s.mem.accessible d len true) (ra : s.mem.accessible a len false)
    (hw : s.mem.accessible (sp-8) 8 true)
    (fit : w/8*ws.length≤len) (b : Bank s.mem a ws) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ u.regs 0=BitVec.ofNat 64 d ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-8,sp),(d,d+len)] ∧ Bank u.mem d ws := by
  refine (memcpy t pc d a len (sp-8) ret r7 r6 r2 r4 hd ha ne
    (by rw [mt];exact wd) (by rw [mt];exact ra) (by omega) (by omega) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])
    (by rw [mt];exact accessible_read_of_write _ hw)).mono ?_
  rintro u ⟨u0,u4,g,m⟩
  have f := memFrame_writeLE' s.mem (sp-8) 8 ret
  rw [m,mt]
  refine ⟨by rw [u4,Nat.sub_add_cancel lo],u0.trans r7,g,?_,(b.pass f (by simp;omega)).copy fit⟩
  exact f.trans (copy_frame _ _ _ _) (by simp;intros;omega)

theorem deliver32 (s : State) (sp d : Nat) (pc : s.rip=0x20b5d8#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h7 : s.regs 7=BitVec.ofNat 64 d)
    (lo : 0x227db0≤sp-8) (hi : sp+264≤2^47)
    (hw : s.mem.accessible (sp-8) 272 true) (hc : HasCopy s.mem)
    (hd : d+256≤2^47) (ne : d+256≤sp-8 ∨ sp+264≤d) (wd : s.mem.accessible d 256 true)
    (b : Bank s.mem (sp+8) (Spec.SHA256.schedule bs)) :
    ReachesRet image (0x20b5e8#64) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ u.regs 0=BitVec.ofNat 64 d ∧ saved s u ∧
      MemFrame s.mem u.mem [(sp-8,sp),(d,d+256)] ∧
      Bank u.mem d (Spec.SHA256.schedule bs) := by
  have ⟨g0,g1⟩ := hc
  have call : ReachesRet image 0x205990 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 d ∧
      t.regs 6=BitVec.ofNat 64 (sp+8) ∧ t.regs 2=256#64 ∧ saved s t ∧
      t.mem=s.mem.writeLE (sp-8) 8 0x20b5e8 := by
    janus64_run until [0x205990]
    all_goals simp [saved,setRegF,BitVec.ofNat_add] <;> bv_omega
  refine chain call ?_
  rintro t tp ⟨t4,t7,t6,t2,g,mt⟩
  refine (moveBank s t sp d (sp+8) 256 0x20b5e8 tp t4 t7 t6 t2 mt
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) wd
    (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega)))
    (accessible_mono _ hw (by omega) (by omega)) (by rw [W32.sch_size];decide) b).mono ?_
  rintro u ⟨u4,u0,gu,f,bu⟩
  exact ⟨u4,u0,g.trans gu,f,bu⟩


theorem deliver64 (s : State) (sp : Nat) (pc : s.rip=0x211853#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (lo : 0x227db0≤sp-8) (hi : sp+1336≤2^47)
    (hw : s.mem.accessible (sp-8) 1344 true) (hc : HasCopy s.mem)
    (b : Bank s.mem (sp+56) (Spec.SHA512.schedule bs)) :
    ReachesRet image (0x21186b#64) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ u.regs 0=BitVec.ofNat 64 (sp+696) ∧ saved s u ∧
      MemFrame s.mem u.mem [(sp-8,sp),(sp+696,sp+696+640)] ∧
      Bank u.mem (sp+696) (Spec.SHA512.schedule bs) := by
  have ⟨g0,g1⟩ := hc
  have call : ReachesRet image 0x205990 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+696) ∧
      t.regs 6=BitVec.ofNat 64 (sp+56) ∧ t.regs 2=640#64 ∧ saved s t ∧
      t.mem=s.mem.writeLE (sp-8) 8 0x21186b := by
    janus64_run until [0x205990]
    all_goals simp [saved,setRegF,BitVec.ofNat_add] <;> bv_omega
  refine chain call ?_
  rintro t tp ⟨t4,t7,t6,t2,g,mt⟩
  refine (moveBank s t sp (sp+696) (sp+56) 640 0x21186b tp t4 t7 t6 t2 mt
    (by omega) (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    (by omega) (accessible_mono _ hw (by omega) (by omega))
    (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega)))
    (accessible_mono _ hw (by omega) (by omega)) (by rw [W64.sch_size];decide) b).mono ?_
  rintro u ⟨u4,u0,gu,f,bu⟩
  exact ⟨u4,u0,g.trans gu,f,bu⟩

end Sha
end HarnessX86.Process
