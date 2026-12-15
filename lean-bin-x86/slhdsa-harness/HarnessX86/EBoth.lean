import HarnessX86.EShort
import HarnessX86.ELong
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

def touched (sp : Nat) := [(sp-1400,sp),(sp+16,sp+24),(sp+32,sp+96),(sp+352,sp+480)]

theorem second (s t : State) (sp a n ret : Nat)
    (pc : t.rip=0x211600#64) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 (sp+32)) (h6 : t.regs 6=0x200348#64)
    (h2 : t.regs 2=BitVec.ofNat 64 (sp+352)) (h1 : t.regs 1=128#64) (h8 : t.regs 8=0#64)
    (st : saved s t) (pre : Memory) (m : t.mem=pre.writeLE (sp-8) 8 ret)
    (facts : MemFrame s.mem pre (longSpace sp) ∧ pre.readLE (sp+16) 8=a ∧
      outBytes pre (sp+352) 128=block (outBytes s.mem a n) 128 n)
    (lo : 0x227db0≤sp-1400) (hi : sp+480≤2^47) (hr : ret<2^47)
    (hw : s.mem.accessible (sp-1400) 1880 true) (c : Constants s.mem) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved s u ∧ MemFrame s.mem u.mem (touched sp) ∧
      u.mem.readLE (sp+16) 8=a ∧ Bank u.mem (sp+32) (long (outBytes s.mem a n) n) := by
  obtain ⟨f,x,b⟩ := facts
  have g := c.pass f (by simp [longSpace];omega)
  have w := (f.accessible _ _ _).trans hw
  refine (call64 {s with mem:=pre} t sp (sp+32) 0x200348 (sp+352) 0 128 ret pc h4 h7 h6 h2 h1 h8
    m lo (by omega) hr (by omega) (by decide) (by omega) (by decide) (by omega) (by omega) (by omega)
    (accessible_mono _ w (by omega) (by omega)) (accessible_mono _ w (by omega) (by omega))
    (ivAccess g.rom) (accessible_read_of_write _ (accessible_mono _ w (by omega) (by omega)))
    g (ivBank g.rom) rfl).mono ?_
  rintro u ⟨u4,tu,gu,bu⟩
  change MemFrame pre _ _ at gu
  change Bank _ _ (Spec.SHA512.compress _ (outBytes pre (sp+352) 128)) at bu
  rw [b] at bu
  exact ⟨u4,st.trans tu,f.trans gu (by simp [touched,longSpace];intros;omega),
    (gu.readLE _ _ (by simp)).trans x,bu⟩

structure Ready (s t : State) (sp a d n : Nat) : Prop where
  r4 : t.regs 4=BitVec.ofNat 64 sp
  src : t.mem.readLE (sp+16) 8=a
  dest : t.mem.readLE (sp+24) 8=d
  small : topReady t sp (short (outBytes s.mem a n) n)
  big : Bank t.mem (sp+32) (long (outBytes s.mem a n) n)
  spill : slots s t.mem (sp+488) pushes
  frame : MemFrame s.mem t.mem [(sp-1400,sp+536)]

theorem both24 (s : State) (sp d a : Nat)
    (pc : s.rip=0x20e630#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47)
    (hw : s.mem.accessible (sp-1400) 1936 true) (ha : a+24≤2^47)
    (hne : sp+536≤a ∨ a+24≤sp-1400) (hr : s.mem.accessible a 24 false)
    (lo : 0x227db0≤sp-1400) (c : Constants s.mem) :
    ReachesRet image 0x20e902 s fun t => Ready s t sp a d 24 := by
  refine chain (short24 s sp d a pc h4 h7 h6 al hi hd (accessible_mono _ hw (by omega) (by omega))
    ha (by omega) hr (by omega) c.rom) ?_
  rintro t tp ⟨t4,t9,⟨r,x,y⟩,f,sl,ptr⟩
  have wt := (f.accessible _ _ _).trans hw
  refine chain (prepare24 t sp a tp t4 t9 ha (by omega) (by omega) al (by omega)
    (accessible_mono _ wt (by omega) (by omega)) ((f.accessible _ _ _).trans hr)) ?_
  rintro u up ⟨u4,u7,u6,u2,u1,u8,gu,mu⟩
  refine (second t u sp a 24 0x20e902 up u4 u7 u6 u2 u1 u8 gu _ mu
    (pad24_ok _ _ _ (by omega)) lo (by omega) (by decide)
    (accessible_mono _ wt (by omega) (by omega)) (c.pass f (by simp;omega))).mono ?_
  rintro w ⟨w4,g,z,src,b⟩
  rw [bytes_frame f _ _ (by simp;omega)] at b
  exact ⟨w4,src,(z.readLE _ _ (by simp [touched])).trans ptr,
    ⟨r.pass g,(z.readLE _ _ (by simp [touched])).trans x,
      (z.readLE _ _ (by simp [touched])).trans y⟩,b,
    sl.frame z (by simp [touched,pushes]),f.trans z (by simp [touched];intros;omega)⟩


theorem both32 (s : State) (sp d a : Nat)
    (pc : s.rip=0x214cd0#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+536))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 a)
    (al : sp%16=0) (hi : sp+536≤2^47) (hd : d<2^47)
    (hw : s.mem.accessible (sp-1400) 1936 true) (ha : a+32≤2^47)
    (hne : sp+536≤a ∨ a+32≤sp-1400) (hr : s.mem.accessible a 32 false)
    (lo : 0x227db0≤sp-1400) (c : Constants s.mem) :
    ReachesRet image 0x214fa7 s fun t => Ready s t sp a d 32 := by
  refine chain (short32 s sp d a pc h4 h7 h6 al hi hd (accessible_mono _ hw (by omega) (by omega))
    ha (by omega) hr (by omega) c.rom) ?_
  rintro t tp ⟨t4,t9,⟨r,x,y⟩,f,sl,ptr⟩
  have wt := (f.accessible _ _ _).trans hw
  refine chain (prepare32 t sp a tp t4 t9 ha (by omega) (by omega) al (by omega)
    (accessible_mono _ wt (by omega) (by omega)) ((f.accessible _ _ _).trans hr)) ?_
  rintro u up ⟨u4,u7,u6,u2,u1,u8,gu,mu⟩
  refine (second t u sp a 32 0x214fa7 up u4 u7 u6 u2 u1 u8 gu _ mu
    (pad32_ok _ _ _ (by omega)) lo (by omega) (by decide)
    (accessible_mono _ wt (by omega) (by omega)) (c.pass f (by simp;omega))).mono ?_
  rintro w ⟨w4,g,z,src,b⟩
  rw [bytes_frame f _ _ (by simp;omega)] at b
  exact ⟨w4,src,(z.readLE _ _ (by simp [touched])).trans ptr,
    ⟨r.pass g,(z.readLE _ _ (by simp [touched])).trans x,
      (z.readLE _ _ (by simp [touched])).trans y⟩,b,
    sl.frame z (by simp [touched,pushes]),f.trans z (by simp [touched];intros;omega)⟩

end Sha.Seed
end HarnessX86.Process
