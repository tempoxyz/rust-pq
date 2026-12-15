import HarnessX86.ESeedCore
import HarnessX86.ESeedFirst
import HarnessX86.ESeedInline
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

theorem run218c20 (s : State) (sp : Nat)
    (pc : s.rip=0x218bc0#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+400≤2^47) (hw : s.mem.accessible (sp+144) 256 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible 0x1228dda 16 false)
    (lo : 0x227db0≤sp) (h : Rom s.mem) :
    ReachesRet image 0x218d4f s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧
      stable rd218cb0.live s t ∧
      MemFrame s.mem t.mem [(sp+144,sp+400)] ∧ mirrors rd218cb0 t ∧
      W32.inRegs rd218cb0 t (seeded (outBytes s.mem 0x1228dda 16) 16) := by
  refine chain (first218c20 s sp pc h4 al (by omega)
    (accessible_mono _ hw (by omega) (by omega)) zero hr) ?_
  rintro t tp ⟨t4,t0,g,mt⟩
  have f : MemFrame s.mem t.mem [(sp+144,sp+144+64)] := by rw [mt];exact words16_frame _ _ _
  refine (run step218c20 link218c20 round218cb0 (by simp [sch218c20,rd218cb0])
    (a:=sp+144) (sp:=sp) rfl rfl (by omega) (by omega) tp t4 t0
    ((f.accessible _ _ _).trans hw) (h.frame f (by simp;omega)) (pk:=outBytes s.mem 0x1228dda 16) (n:=16)
    (by rw [mt];exact words16_bank _ _ _)).mono ?_
  rintro u ⟨u4,k,r,al',uv⟩
  exact ⟨u4,g.trans k,
    f.trans r (by simp;intros;omega),al',uv⟩

theorem run20e720 (s : State) (sp a : Nat)
    (pc : s.rip=0x20e6bf#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+352≤2^47) (hw : s.mem.accessible (sp+96) 256 true)
    (zero : s.xmm 0=0#128)
    (h6 : s.regs 6=BitVec.ofNat 64 a) (ha : a+24≤2^47)
    (hr : s.mem.accessible a 24 false)
    (h1 : s.regs 1=BitVec.ofNat 64 (s.mem.readLE (a+16) 4))
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (a+20) 4))
    (lo : 0x227db0≤sp) (h : Rom s.mem) :
    ReachesRet image 0x20e828 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧
      stable rd20e7a0.live s t ∧
      MemFrame s.mem t.mem [(sp+96,sp+352)] ∧ mirrors rd20e7a0 t ∧
      W32.inRegs rd20e7a0 t (seeded (outBytes s.mem a 24) 24) := by
  refine chain (first20e720 s sp a pc h4 al (by omega)
    (accessible_mono _ hw (by omega) (by omega)) zero h6 ha hr h1 h0) ?_
  rintro t tp ⟨t4,t0,g,mt⟩
  have f : MemFrame s.mem t.mem [(sp+96,sp+96+64)] := by rw [mt];exact words24_frame _ _ _
  refine (run step20e720 link20e720 round20e7a0 (by simp [sch20e720,rd20e7a0])
    (a:=sp+96) (sp:=sp) rfl rfl (by omega) (by omega) tp t4 t0
    ((f.accessible _ _ _).trans hw) (h.frame f (by simp;omega)) (pk:=outBytes s.mem a 24) (n:=24)
    (by rw [mt];exact words24_bank _ _ _)).mono ?_
  rintro u ⟨u4,k,r,al',uv⟩
  exact ⟨u4,g.trans k,
    f.trans r (by simp;intros;omega),al',uv⟩

theorem run214dd0 (s : State) (sp a : Nat)
    (pc : s.rip=0x214d59#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+352≤2^47) (hw : s.mem.accessible (sp+96) 256 true)
    (zero : s.xmm 0=0#128)
    (h6 : s.regs 6=BitVec.ofNat 64 a) (ha : a+32≤2^47)
    (hne : a+32≤sp+96 ∨ sp+160≤a)
    (hr : s.mem.accessible a 32 false)
    (lo : 0x227db0≤sp) (h : Rom s.mem) :
    ReachesRet image 0x214ed8 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧
      stable rd214e50.live s t ∧
      MemFrame s.mem t.mem [(sp+96,sp+352)] ∧ mirrors rd214e50 t ∧
      W32.inRegs rd214e50 t (seeded (outBytes s.mem a 32) 32) := by
  refine chain (first214dd0 s sp a pc h4 al (by omega)
    (accessible_mono _ hw (by omega) (by omega)) zero h6 ha hne hr) ?_
  rintro t tp ⟨t4,t0,g,mt⟩
  have f : MemFrame s.mem t.mem [(sp+96,sp+96+64)] := by rw [mt];exact words32_frame _ _ _
  refine (run step214dd0 link214dd0 round214e50 (by simp [sch214dd0,rd214e50])
    (a:=sp+96) (sp:=sp) rfl rfl (by omega) (by omega) tp t4 t0
    ((f.accessible _ _ _).trans hw) (h.frame f (by simp;omega)) (pk:=outBytes s.mem a 32) (n:=32)
    (by rw [mt];exact words32_bank _ _ _)).mono ?_
  rintro u ⟨u4,k,r,al',uv⟩
  exact ⟨u4,g.trans k,
    f.trans r (by simp;intros;omega),al',uv⟩

theorem run206030 (s : State) (sp : Nat)
    (pc : s.rip=0x205fcc#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+800≤2^47) (hw : s.mem.accessible (sp+544) 256 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible (sp+144) 16 false)
    (lo : 0x227db0≤sp) (h : Rom s.mem) :
    ReachesRet image 0x20614f s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧
      stable rd2060c0.live s t ∧
      MemFrame s.mem t.mem [(sp+544,sp+800)] ∧ mirrors rd2060c0 t ∧
      W32.inRegs rd2060c0 t (seeded (outBytes s.mem (sp+144) 16) 16) := by
  refine chain (first206030 s sp pc h4 al (by omega)
    (accessible_mono _ hw (by omega) (by omega)) zero hr) ?_
  rintro t tp ⟨t4,t0,g,mt⟩
  have f : MemFrame s.mem t.mem [(sp+544,sp+544+64)] := by rw [mt];exact words16_frame _ _ _
  refine (run step206030 link206030 round2060c0 (by simp [sch206030,rd2060c0])
    (a:=sp+544) (sp:=sp) rfl rfl (by omega) (by omega) tp t4 t0
    ((f.accessible _ _ _).trans hw) (h.frame f (by simp;omega)) (pk:=outBytes s.mem (sp+144) 16) (n:=16)
    (by rw [mt];exact words16_bank _ _ _)).mono ?_
  rintro u ⟨u4,k,r,al',uv⟩
  exact ⟨u4,g.trans k,
    f.trans r (by simp;intros;omega),al',uv⟩

theorem run225922 (s : State) (sp : Nat)
    (pc : s.rip=0x2258c7#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (al : sp%16=0) (hi : sp+592≤2^47) (hw : s.mem.accessible (sp+336) 256 true)
    (zero : s.xmm 0=0#128)
    (hr : s.mem.accessible (sp+272) 16 false)
    (read : s.mem.accessible (sp+56) 8 false)
    (lo : 0x227db0≤sp) (h : Rom s.mem) :
    ReachesRet image 0x225a3c s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧
      t.regs 2=BitVec.ofNat 64 (s.mem.readLE (sp+56) 8) ∧ t.regs 14=s.regs 14 ∧ t.regs 15=s.regs 15 ∧
      MemFrame s.mem t.mem [(sp+336,sp+592)] ∧ mirrors rd2259a9 t ∧
      W32.inRegs rd2259a9 t (seeded (outBytes s.mem (sp+272) 16) 16) := by
  refine chain (first225922 s sp pc h4 al (by omega)
    (accessible_mono _ hw (by omega) (by omega)) zero hr read) ?_
  rintro t tp ⟨t4,t0,t2,t14,t15,mt⟩
  have f : MemFrame s.mem t.mem [(sp+336,sp+336+64)] := by rw [mt];exact words16_frame _ _ _
  refine (run step225922 link225922 round2259a9 (by simp [sch225922,rd2259a9])
    (a:=sp+336) (sp:=sp) rfl rfl (by omega) (by omega) tp t4 t0
    ((f.accessible _ _ _).trans hw) (h.frame f (by simp;omega)) (pk:=outBytes s.mem (sp+272) 16) (n:=16)
    (by rw [mt];exact words16_bank _ _ _)).mono ?_
  rintro u ⟨u4,k,r,al',uv⟩
  exact ⟨u4,(k 2 (by decide)).trans t2,(k 14 (by decide)).trans t14,(k 15 (by decide)).trans t15,
    f.trans r (by simp;intros;omega),al',uv⟩

end Sha.Seed
end HarnessX86.Process
