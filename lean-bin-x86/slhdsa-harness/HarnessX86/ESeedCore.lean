import HarnessX86.ESeedWords
import HarnessX86.DLoops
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

def link (l : Loop) (q : Round) : Prop :=
  ∀ s : State, s.rip=BitVec.ofNat 64 l.done →
    ReachesRet image (BitVec.ofNat 64 q.head) s fun t =>
      t.regs 4=s.regs 4 ∧ t.regs q.idx=0#64 ∧ stable q.live s t ∧ t.mem=s.mem ∧
      W32.inRegs q t (W32.beginState Spec.SHA256.H0)

def seeded (pk : Bytes) (n : Nat) :=
  W32.rounds (Spec.SHA256.schedule (block pk 64 n))
    (W32.beginState Spec.SHA256.H0) 64

theorem short_eq (pk : Bytes) (n : Nat) :
    short pk n=W32.feed Spec.SHA256.H0 (seeded pk n) := W32.feed_spec _ _

theorem run {l : Loop} {q : Round} (sc : W32.Step l) (entry : link l q) (rc : W32.Body q)
    (lq : ∀ i, i∈q.live → i∈l.live)
    (pa : sp+l.up=a+l.down) (pb : sp+q.up=a+q.down) (hi : a+256≤2^47) (lo : 0x227db0≤a)
    (pc : s.rip=BitVec.ofNat 64 l.head) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (ix : s.regs l.idx=16#64) (hw : s.mem.accessible a 256 true) (h : Rom s.mem)
    (b : Bank s.mem a (Spec.SHA256.blockWords (block pk 64 n))) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable q.live s t ∧
      MemFrame s.mem t.mem [(a+64,a+256)] ∧ mirrors q t ∧ W32.inRegs q t (seeded pk n) := by
  refine chain (sc.correct pa hi pc h4 ix hw b) ?_
  rintro t tp ⟨t4,_,k,f,bt⟩
  refine chain (entry t tp) ?_
  rintro u up ⟨u4,ix',k',mu,uv⟩
  have fu : MemFrame s.mem u.mem [(a+64,a+256)] := by rw [mu];exact f
  refine (rc.correct pb hi up (u4.trans t4) ix' uv
    ((fu.accessible _ _ _).trans (accessible_read_of_write _ hw)) (h.frame fu (by simp;omega))
    (bs:=block pk 64 n) (by rw [mu];exact bt)).mono ?_
  rintro r ⟨r4,_,kr,mr,al,res⟩
  exact ⟨r4,(show stable q.live s t from fun j hj => k j (lq j hj)).trans (k'.trans kr),
    by rw [mr];exact fu,al,res⟩

theorem link218c20 : link sch218c20 rd218cb0 := by
  intro s pc
  simp only [sch218c20,rd218cb0,W32.inRegs] at pc ⊢
  janus64_run until [0x218cb0]
  all_goals simp [stable,setRegF] <;> decide +kernel

theorem link20e720 : link sch20e720 rd20e7a0 := by
  intro s pc
  simp only [sch20e720,rd20e7a0,W32.inRegs] at pc ⊢
  janus64_run until [0x20e7a0]
  all_goals simp [stable,setRegF] <;> decide +kernel

theorem link214dd0 : link sch214dd0 rd214e50 := by
  intro s pc
  simp only [sch214dd0,rd214e50,W32.inRegs] at pc ⊢
  janus64_run until [0x214e50]
  all_goals simp [stable,setRegF] <;> decide +kernel

theorem link206030 : link sch206030 rd2060c0 := by
  intro s pc
  simp only [sch206030,rd2060c0,W32.inRegs] at pc ⊢
  janus64_run until [0x2060c0]
  all_goals simp [stable,setRegF] <;> decide +kernel

theorem link225922 : link sch225922 rd2259a9 := by
  intro s pc
  simp only [sch225922,rd2259a9,W32.inRegs] at pc ⊢
  janus64_run until [0x2259a9]
  all_goals simp [stable,setRegF] <;> decide +kernel

end Sha.Seed
end HarnessX86.Process
