import HarnessX86.ESeedZero
import HarnessX86.ESeedRun
import HarnessX86.EFeed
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

def topReady (s : State) (sp : Nat) (v : List Spec.SHA256.Word) :=
  lowRegs s v ∧ s.mem.readLE (sp+8) 4=v[6]!.toNat ∧ s.mem.readLE (sp+12) 4=v[7]!.toNat

theorem top_ok {v : List Spec.SHA256.Word} (m : t.mem=top2 s.mem sp v) (r : lowRegs t v) :
    MemFrame s.mem t.mem [(sp+8,sp+16)] ∧ topReady t sp v := by
  refine ⟨?_,r,?_,?_⟩
  · rw [m,top2]
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  · rw [m,top2,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)
  · rw [m,top2,readLE_writeLE_self]
    exact Nat.mod_eq_of_lt (BitVec.isLt _)

theorem frame_zero
    (g : MemFrame ((spill s (sp+488) pushes).writeLE (sp+24) 8 d) t.mem [(sp+160,sp+352)])
    (hd : d<2^47) : MemFrame s.mem t.mem [(sp,sp+536)] ∧ slots s t.mem (sp+488) pushes ∧
    t.mem.readLE (sp+24) 8=d := by
  have g' : MemFrame (spill s (sp+488) pushes) t.mem [(sp,sp+352)] :=
    (memFrame_writeLE' _ _ _ _).trans g (by simp;intros;omega)
  refine ⟨(spill_frame _ _ _).trans g' (by simp [pushes];intros;omega),
    (spill_ok _ _ _).frame g' (by simp),?_⟩
  rw [g.readLE _ _ (by simp),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem short24 (s : State) (sp d a : Nat)
    (pc : s.rip=0x20e630#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47) (hw : s.mem.accessible sp 536 true)
    (ha : a+24≤2^47) (hne : sp+536≤a ∨ a+24≤sp) (hr : s.mem.accessible a 24 false)
    (lo : 0x227db0≤sp) (c : Rom s.mem) :
    ReachesRet image 0x20e868 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 9=BitVec.ofNat 64 a ∧
      topReady t sp (short (outBytes s.mem a 24) 24) ∧
      MemFrame s.mem t.mem [(sp,sp+536)] ∧ slots s t.mem (sp+488) pushes ∧
      t.mem.readLE (sp+24) 8=d := by
  refine chain (zero24 s sp d a pc h4 h7 h6 al hi hd hw ha hne hr) ?_
  rintro t tp ⟨t4,t6,t9,z,t1,t0,mt⟩
  obtain ⟨f,push,ptr⟩ := frame_zero (s:=s) (sp:=sp) (t:=t) (by rw [mt];exact clear24_frame _ _) hd
  refine chain (run20e720 t sp a tp t4 al (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) z t6 ha
    ((f.accessible _ _ _).trans hr)
    (by rw [f.readLE _ _ (by simp;omega)];exact t1)
    (by rw [f.readLE _ _ (by simp;omega)];exact t0)
    lo (c.frame f (by simp;omega))) ?_
  rintro u up ⟨u4,k,g,al',res⟩
  rw [bytes_frame f _ _ (by simp;omega)] at res
  have fg := f.trans g (rs'':=[(sp,sp+536)]) (by simp;intros;omega)
  refine (feed24 u sp _ up u4 (by omega)
    ((fg.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) al' res).mono ?_
  rintro w ⟨w4,w9,live,m⟩
  obtain ⟨fw,top⟩ := top_ok m live
  rw [← short_eq] at top
  refine ⟨w4,w9.trans ((k 9 (by decide)).trans t9),top,fg.trans fw (by simp;intros;omega),
    (push.frame g (by simp)).frame fw (by simp),?_⟩
  rw [fw.readLE _ _ (by simp),g.readLE _ _ (by simp),ptr]


theorem short32 (s : State) (sp d a : Nat)
    (pc : s.rip=0x214cd0#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47) (hw : s.mem.accessible sp 536 true)
    (ha : a+32≤2^47) (hne : sp+536≤a ∨ a+32≤sp) (hr : s.mem.accessible a 32 false)
    (lo : 0x227db0≤sp) (c : Rom s.mem) :
    ReachesRet image 0x214f18 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 9=BitVec.ofNat 64 a ∧
      topReady t sp (short (outBytes s.mem a 32) 32) ∧
      MemFrame s.mem t.mem [(sp,sp+536)] ∧ slots s t.mem (sp+488) pushes ∧
      t.mem.readLE (sp+24) 8=d := by
  refine chain (zero32 s sp d a pc h4 h7 h6 al hi hd hw) ?_
  rintro t tp ⟨t4,t6,t9,z,mt⟩
  obtain ⟨f,push,ptr⟩ := frame_zero (s:=s) (sp:=sp) (t:=t) (by rw [mt];exact clear32_frame _ _) hd
  refine chain (run214dd0 t sp a tp t4 al (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) z t6 ha
    (by omega) ((f.accessible _ _ _).trans hr) lo (c.frame f (by simp;omega))) ?_
  rintro u up ⟨u4,k,g,al',res⟩
  rw [bytes_frame f _ _ (by simp;omega)] at res
  have fg := f.trans g (rs'':=[(sp,sp+536)]) (by simp;intros;omega)
  refine (feed32 u sp _ up u4 (by omega)
    ((fg.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega))) al' res).mono ?_
  rintro w ⟨w4,w9,live,m⟩
  obtain ⟨fw,top⟩ := top_ok m live
  rw [← short_eq] at top
  refine ⟨w4,w9.trans ((k 9 (by decide)).trans t9),top,fg.trans fw (by simp;intros;omega),
    (push.frame g (by simp)).frame fw (by simp),?_⟩
  rw [fw.readLE _ _ (by simp),g.readLE _ _ (by simp),ptr]

end Sha.Seed
end HarnessX86.Process
