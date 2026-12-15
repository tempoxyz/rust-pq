import HarnessX86.EEmit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

theorem inline218c20 (s : State) (sp : Nat) (pc : s.rip=0x218bc0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0)
    (lo : 0x1228dea≤sp) (hi : sp+400≤2^47)
    (hw : s.mem.accessible sp 400 true) (h : Rom s.mem)
    (zero : s.xmm 0=0#128) (hr : s.mem.accessible 0x1228dda 16 false) :
    ReachesRet image 0x218dd1 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=s.regs 1 ∧ t.regs 14=s.regs 14 ∧
      t.regs 7=BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs 7)-1#32) ∧
      MemFrame s.mem t.mem [(sp+32,sp+144),(sp+144,sp+400)] ∧
      Cached t.mem (sp+32) 16 (outBytes s.mem 0x1228dda 16) := by
  refine chain (run218c20 s sp pc h4 al hi (accessible_mono _ hw (by omega) (by omega)) zero
    hr (by omega) h) ?_
  rintro t tp ⟨t4,g,f,m,v⟩
  refine chain (plus218c20 t _ tp m v) ?_
  rintro u up ⟨u4,mu,u7,k,r⟩
  have fu : MemFrame s.mem u.mem [(sp+144,sp+400)] := by rw [mu];exact f
  have same : outBytes s.mem 0x1228dda 16=outBytes u.mem 0x1228dda 16 :=
    (bytes_frame fu _ _ (by simp;omega)).symm
  rw [← short_eq,same] at r
  refine (emit218c20 u sp _ up (u4.trans t4) al lo (by omega)
    ((fu.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((fu.accessible _ _ _).trans hr) r).mono ?_
  rintro w ⟨_,wg,mw⟩
  obtain ⟨q,ready⟩ := make16_ok u.mem (sp+32) 0x1228dda
  rw [wg,mw,same]
  refine ⟨u4.trans t4,(k 1 (by decide)).trans (g 1 (by decide)),(k 14 (by decide)).trans (g 14 (by decide)),by rw [u7,g 7 (by decide)],?_,ready⟩
  exact fu.trans q (by simp;intros;omega)

theorem inline206030 (s : State) (sp : Nat) (pc : s.rip=0x205fcc#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0)
    (lo : 0x1228dea≤sp) (hi : sp+800≤2^47)
    (hw : s.mem.accessible sp 800 true) (h : Rom s.mem)
    (zero : s.xmm 0=0#128) (hr : s.mem.accessible 0x1228dda 16 false)
    (eq : outBytes s.mem (sp+144) 16=outBytes s.mem 0x1228dda 16) :
    ReachesRet image 0x2061fe s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 9=s.regs 9 ∧ t.regs 12=s.regs 12 ∧
      t.mem.readLE (sp+124) 4=(short (outBytes s.mem 0x1228dda 16) 16)[1]!.toNat ∧
      MemFrame s.mem t.mem [(sp+124,sp+128),(sp+384,sp+496),(sp+544,sp+800)] ∧
      Cached t.mem (sp+384) 16 (outBytes s.mem 0x1228dda 16) := by
  refine chain (run206030 s sp pc h4 al hi (accessible_mono _ hw (by omega) (by omega)) zero
    (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega))) (by omega) h) ?_
  rintro t tp ⟨t4,g,f,m,v⟩
  rw [eq] at v
  refine chain (plus206030 t _ tp m v) ?_
  rintro u up ⟨u4,mu,k,r⟩
  have fu : MemFrame s.mem u.mem [(sp+544,sp+800)] := by rw [mu];exact f
  have same : outBytes s.mem 0x1228dda 16=outBytes u.mem 0x1228dda 16 :=
    (bytes_frame fu _ _ (by simp;omega)).symm
  rw [← short_eq,same] at r
  refine (emit206030 u sp _ up (u4.trans t4) al lo (by omega)
    ((fu.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((fu.accessible _ _ _).trans hr) r).mono ?_
  rintro w ⟨_,wg,mw⟩
  obtain ⟨q,ready⟩ := make16_ok u.mem (sp+384) 0x1228dda
  rw [wg,mw,same]
  refine ⟨u4.trans t4,(k 9 (by decide)).trans (g 9 (by decide)),(k 12 (by decide)).trans (g 12 (by decide)),?_,?_,?_⟩
  · rw [readLE_writeLE_self]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact fu.trans q (by simp;intros;omega)
  · exact ready.pass (memFrame_writeLE' _ _ _ _) (by simp)

theorem inline225922 (s : State) (sp : Nat) (pc : s.rip=0x2258c7#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (al : sp%16=0)
    (lo : 0x1228dea≤sp) (hi : sp+592≤2^47)
    (hw : s.mem.accessible sp 592 true) (h : Rom s.mem)
    (zero : s.xmm 0=0#128) (hr : s.mem.accessible 0x1228dba 16 false)
    (eq : outBytes s.mem (sp+272) 16=outBytes s.mem 0x1228dba 16) :
    ReachesRet image 0x225ae7 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 14=s.regs 14 ∧ t.regs 15=s.regs 15 ∧
      t.regs 2=BitVec.ofNat 64 (s.mem.readLE (sp+56) 8) ∧
      MemFrame s.mem t.mem [(sp+160,sp+272),(sp+336,sp+592)] ∧
      Cached t.mem (sp+160) 16 (outBytes s.mem 0x1228dba 16) := by
  refine chain (run225922 s sp pc h4 al hi (accessible_mono _ hw (by omega) (by omega)) zero
    (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega)))
    (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega))) (by omega) h) ?_
  rintro t tp ⟨t4,t2,t14,t15,f,m,v⟩
  rw [eq] at v
  refine chain (plus225922 t _ tp m v) ?_
  rintro u up ⟨u4,mu,k,r⟩
  have fu : MemFrame s.mem u.mem [(sp+336,sp+592)] := by rw [mu];exact f
  have same : outBytes s.mem 0x1228dba 16=outBytes u.mem 0x1228dba 16 :=
    (bytes_frame fu _ _ (by simp;omega)).symm
  rw [← short_eq,same] at r
  refine (emit225922 u sp _ up (u4.trans t4) al lo (by omega)
    ((fu.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((fu.accessible _ _ _).trans hr) r).mono ?_
  rintro w ⟨_,wg,mw⟩
  obtain ⟨q,ready⟩ := make16_ok u.mem (sp+160) 0x1228dba
  rw [wg,mw,same]
  refine ⟨u4.trans t4,(k 14 (by decide)).trans t14,(k 15 (by decide)).trans t15,(k 2 (by decide)).trans t2,?_,ready⟩
  exact fu.trans q (by simp;intros;omega)

end Sha.Seed
end HarnessX86.Process
