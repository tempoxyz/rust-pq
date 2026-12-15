import HarnessX86.DCompress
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

/-- The call frame is expressed relative to the caller's stack pointer. -/
theorem call32 (s t : State) (sp d a i n ret : Nat)
    (pc : t.rip=0x20b3b0#64) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d)
    (h6 : t.regs 6=BitVec.ofNat 64 a) (h2 : t.regs 2=BitVec.ofNat 64 n)
    (h1 : t.regs 1=BitVec.ofNat 64 i)
    (m : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (lo : 0x227db0≤sp-280) (hs : sp≤2^47) (hr : ret<2^47)
    (hd : d+256≤2^47) (ha : a+n≤2^47) (hi : i+64≤n)
    (nd : sp≤d ∨ d+256≤sp-280) (na : sp≤a+i ∨ a+i+64≤sp-280)
    (hw : s.mem.accessible (sp-280) 280 true) (wd : s.mem.accessible d 256 true)
    (ra : s.mem.accessible (a+i) 64 false)
    (c : Constants s.mem) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ u.regs 0=BitVec.ofNat 64 d ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-280,sp),(d,d+256)] ∧
      Bank u.mem d (Spec.SHA256.schedule (outBytes s.mem (a+i) 64)) := by
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [m]
    exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp <;> intros <;> omega)
  have ct := c.pass f (by simp;omega)
  have ret0 : t.mem.readLE (sp-272+264) 8=ret := by
    rw [m,show sp-272+264=sp-8 by omega,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have top : t.regs 4=BitVec.ofNat 64 (sp-272+264) := by rw [show sp-272+264=sp-8 by omega,h4]
  have wt : t.mem.accessible (sp-272-8) 280 true :=
    (f.accessible _ _ _).trans (by rw [Nat.sub_sub];exact hw)
  have g := schedule32 t (sp-272) d a i n ret pc top h7 h6 h2 h1 hi ha
    (by omega) (by omega) hd (by omega) (by omega) wt ((f.accessible _ _ _).trans wd)
    ((f.accessible _ _ _).trans ra) ct.copy hr ret0
  refine g.mono ?_
  rintro u ⟨u4,u0,gu,fu,bu⟩
  rw [bytes_frame f _ _ (by simp;omega)] at bu
  exact ⟨by rw [u4,Nat.sub_add_cancel (by omega)],u0,gu,f.trans fu (by simp;intros;omega),bu⟩


/-- The call frame is expressed relative to the caller's stack pointer. -/
theorem call64 {v : List Spec.SHA512.Word} (s t : State) (sp d p a i n ret : Nat)
    (pc : t.rip=0x211600#64) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d)
    (h6 : t.regs 6=BitVec.ofNat 64 p) (h2 : t.regs 2=BitVec.ofNat 64 a)
    (h1 : t.regs 1=BitVec.ofNat 64 n) (h8 : t.regs 8=BitVec.ofNat 64 i)
    (m : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (lo : 0x227db0≤sp-1400) (hs : sp≤2^47) (hr : ret<2^47)
    (hd : d+64≤2^47) (hp : p+64≤2^47) (ha : a+n≤2^47) (hi : i+128≤n)
    (nd : sp≤d ∨ d+64≤sp-1400) (np : sp≤p ∨ p+64≤sp-1400)
    (na : sp≤a+i ∨ a+i+128≤sp-1400)
    (hw : s.mem.accessible (sp-1400) 1400 true) (wd : s.mem.accessible d 64 true)
    (rp : s.mem.accessible p 64 false) (ra : s.mem.accessible (a+i) 128 false)
    (c : Constants s.mem) (b : Bank s.mem p v) (hv : v.length=8) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-1400,sp),(d,d+64)] ∧
      Bank u.mem d (Spec.SHA512.compress v (outBytes s.mem (a+i) 128)) := by
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [m]
    exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp <;> intros <;> omega)
  have ct := c.pass f (by simp;omega)
  have ret0 : t.mem.readLE (sp-1392+1384) 8=ret := by
    rw [m,show sp-1392+1384=sp-8 by omega,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have top : t.regs 4=BitVec.ofNat 64 (sp-1392+1384) := by rw [show sp-1392+1384=sp-8 by omega,h4]
  have wt : t.mem.accessible (sp-1392-8) 1400 true :=
    (f.accessible _ _ _).trans (by rw [Nat.sub_sub];exact hw)
  have g := W64.correct t (sp-1392) d p a i n ret pc top h7 h6 h2 h1 h8 hi ha
    (by omega) (by omega) hd hp (by omega) (by omega) (by omega) wt ((f.accessible _ _ _).trans ra)
    ((f.accessible _ _ _).trans wd) ((f.accessible _ _ _).trans rp) ct hr ret0
    (b.pass f (by simp [hv];omega)) hv
  refine g.mono ?_
  rintro u ⟨u4,gu,fu,bu⟩
  rw [bytes_frame f _ _ (by simp;omega)] at bu
  exact ⟨by rw [u4,Nat.sub_add_cancel (by omega)],gu,f.trans fu (by simp;intros;omega),bu⟩

end Sha
end HarnessX86.Process
