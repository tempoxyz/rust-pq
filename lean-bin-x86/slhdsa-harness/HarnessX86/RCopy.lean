import HarnessX86.RSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

def CopyBlock (pc ret dr sr dst src : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs dr = BitVec.ofNat 64 (sp+dst) → s.regs sr = BitVec.ofNat 64 (sp+src) →
    8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+dst) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+src) ∧ t.regs 2 = 208 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-8) 8 ret

def Resume (r : R) : Prop :=
  ∀ (s : State) (sp k : Nat), s.rip = BitVec.ofNat 64 r.copy1 → s.regs 4 = BitVec.ofNat 64 sp →
    sp+r.bb+208 ≤ 2^47 → s.mem.accessible (sp+r.bb+200) 8 false →
    s.mem.readLE (sp+r.bb+200) 8 = k →
    ReachesRet image (BitVec.ofNat 64 r.three.head) s fun t =>
      stable s t ∧ t.regs 0 = BitVec.ofNat 64 k ∧ t.regs 5 = 0 ∧ t.mem = s.mem

macro "r_copy" : tactic => `(tactic| (
  rintro s sp pc h4 hd hs lo hi hw ⟨ha,hg⟩
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

macro "r_resume " hd:num : tactic => `(tactic| (
  intro s sp k pc h4 hi hw h
  simp only [Nat.add_assoc,Nat.reduceAdd] at hi hw h
  janus64_run until [$hd]
  exact by simp [stable,setRegF]))

theorem copyAB16 : CopyBlock v16.two.done v16.copy1 v16.br v16.ar v16.bb v16.aa := by r_copy
theorem copyBA16 : CopyBlock v16.three.done v16.copy2 v16.ar v16.br v16.aa v16.bb := by r_copy
theorem resume16 : Resume v16 := by r_resume 0x21be79

theorem copyAB24 : CopyBlock v24.two.done v24.copy1 v24.br v24.ar v24.bb v24.aa := by r_copy
theorem copyBA24 : CopyBlock v24.three.done v24.copy2 v24.ar v24.br v24.aa v24.bb := by r_copy
theorem resume24 : Resume v24 := by r_resume 0x21f649

theorem copyAB32 : CopyBlock v32.two.done v32.copy1 v32.br v32.ar v32.bb v32.aa := by r_copy
theorem copyBA32 : CopyBlock v32.three.done v32.copy2 v32.ar v32.br v32.aa v32.bb := by r_copy
theorem resume32 : Resume v32 := by r_resume 0x222ef9

theorem CopyBlock.run {pc ret dr sr dst src : Nat} (c : CopyBlock pc ret dr sr dst src)
    (e : Space r z s.mem) (hp : s.rip = BitVec.ofNat 64 pc)
    (h4 : s.regs 4 = BitVec.ofNat 64 z.sp)
    (hd : s.regs dr = BitVec.ofNat 64 (z.sp+dst)) (hs : s.regs sr = BitVec.ofNat 64 (z.sp+src))
    (hr : ret < 2^47) (dt : dst+208 ≤ r.frame) (st : src+208 ≤ r.frame)
    (sep : dst+208 ≤ src ∨ src+208 ≤ dst) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      stable s t ∧ MemFrame s.mem t.mem [(z.sp-8,z.sp),(z.sp+dst,z.sp+dst+208)] ∧
      sponge t.mem (z.sp+dst) = sponge s.mem (z.sp+src) := by
  have lo := e.lo
  have hi := e.hi
  refine chain (c s z.sp hp h4 hd hs (by omega) (by omega)
    (e.wr (by omega) (by omega)) e.const.copy) ?_
  rintro t tp ⟨t4,t7,t6,t2,st,mt⟩
  refine (copy_call s t z.sp (z.sp+dst) (z.sp+src) ret tp t4 t7 t6 t2 mt (by omega) (by omega) hr
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,su,fu,eu⟩
  exact ⟨stable.ret (st.trans su) (u4.trans h4.symm),fu,eu⟩

end Recovery
end HarnessX86.Process
