import HarnessX86.CConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Copy (r : C) (pc ret dst src : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    s.regs r.ar = BitVec.ofNat 64 (sp+r.aa) →
    8 ≤ sp → sp+r.v.save ≤ 2^47 → s.mem.accessible (sp-8) 8 true → HasCopy s.mem →
    ReachesRet image 0x205990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+dst) ∧
      t.regs 6 = BitVec.ofNat 64 (sp+src) ∧ t.regs 2 = 208 ∧ saved s t ∧
      t.mem = s.mem.writeLE (sp-8) 8 ret

def Resume (r : C) : Prop :=
  ∀ (s : State) (sp k : Nat), s.rip = BitVec.ofNat 64 r.ab → s.regs 4 = BitVec.ofNat 64 sp →
    sp+r.bb+208 ≤ 2^47 → s.mem.accessible (sp+r.bb+200) 8 false →
    s.mem.readLE (sp+r.bb+200) 8 = k →
    ReachesRet image (BitVec.ofNat 64 r.third.head) s fun t =>
      Stream.Keep r.ix s t ∧ t.regs 0 = BitVec.ofNat 64 k ∧ t.regs r.ix = 0 ∧ t.mem = s.mem

macro "sc_copy " v:term : tactic => `(tactic| (
  rintro s sp pc h4 ha lo hi hw ⟨acc,hg⟩
  simp only [$v:term] at ha hi
  janus64_run until [0x205990]
  all_goals repeat' first | apply And.intro | rfl | bv_omega))

macro "sc_resume " v:term " to " hd:num : tactic => `(tactic| (
  intro s sp k pc h4 hi hw h
  simp only [$v:term,Nat.add_assoc,Nat.reduceAdd] at hi hw h
  janus64_run until [$hd]
  intro w a b
  simp [Stream.live] at a
  simp [setRegF,b,show w≠0 by omega]))

theorem ab16 : Copy c16 c16.second.done c16.ab c16.bb c16.aa := by sc_copy c16
theorem ba16 : Copy c16 c16.third.done c16.ba c16.aa c16.bb := by sc_copy c16
theorem resume16 : Resume c16 := by sc_resume c16 to 0x219c69
theorem ab24 : Copy c24 c24.second.done c24.ab c24.bb c24.aa := by sc_copy c24
theorem ba24 : Copy c24 c24.third.done c24.ba c24.aa c24.bb := by sc_copy c24
theorem resume24 : Resume c24 := by sc_resume c24 to 0x21d749
theorem ab32 : Copy c32 c32.second.done c32.ab c32.bb c32.aa := by sc_copy c32
theorem ba32 : Copy c32 c32.third.done c32.ba c32.aa c32.bb := by sc_copy c32
theorem resume32 : Resume c32 := by sc_resume c32 to 0x221069

theorem Copy.run {pc ret dst src : Nat} (c : Copy r pc ret dst src)
    (e : SignF.Space r.v sp s.mem) (hp : s.rip = BitVec.ofNat 64 pc)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (ha : s.regs r.ar = BitVec.ofNat 64 (sp+r.aa))
    (hr : ret < 2^47) (dt : dst+208 ≤ r.v.save) (st : src+208 ≤ r.v.save)
    (sep : dst+208 ≤ src ∨ src+208 ≤ dst) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      Stream.Keep r.ix s t ∧ MemFrame s.mem t.mem [(sp-8,sp),(sp+dst,sp+dst+208)] ∧
      sponge t.mem (sp+dst) = sponge s.mem (sp+src) := by
  have lo := e.lo
  have hi := e.hi
  refine chain (c s sp hp h4 ha (by omega) hi (e.wr (by omega) (by omega)) e.tables.copy) ?_
  rintro t tp ⟨t4,t7,t6,t2,st,mt⟩
  refine (copy_call s t sp (sp+dst) (sp+src) ret tp t4 t7 t6 t2 mt (by omega) (by omega) hr
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,su,fu,eu⟩
  exact ⟨Stream.keepOfSaved (st.trans su) (u4.trans h4.symm),fu,eu⟩

end SignChain
end HarnessX86.Process
