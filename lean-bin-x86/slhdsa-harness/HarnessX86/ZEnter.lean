import HarnessX86.ZConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

def startMem (v : Z) (s : State) (sp out par : Nat) :=
  let m := (spill s (sp+v.s.save) Serialize.pushes).writeLE (sp+v.s.par) 8 par
  if v.n=24 then m.writeLE (sp+v.s.out) 8 out else m

def loaded (v : Z) (s : State) (sp out par : Nat) :=
  copyMem (copyMem (startMem v s sp out par) (sp+v.s.sk) Verify.seed v.n)
    (sp+v.key) (Verify.seed+v.n) v.n

def prior (v : Z) (s : State) (out : Nat) :=
  v.n≠24 → s.regs v.outreg=BitVec.ofNat 64 out

def Enter (v : Z) : Prop :=
  ∀ (s : State) (sp out par : Nat), s.rip=BitVec.ofNat 64 v.s.entry →
    s.regs 4=BitVec.ofNat 64 (sp+v.s.frame-8) → s.regs 7=BitVec.ofNat 64 out →
    s.regs 6=BitVec.ofNat 64 par → bssEnd+4096≤sp → sp%16=0 → sp+v.s.frame≤2^47 →
    out<2^47 → par<2^47 → s.mem.accessible sp v.s.frame true → s.mem.accessible inputBase inputSize false →
    ReachesRet image (BitVec.ofNat 64 v.first) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 3=s.regs 1 ∧ t.regs 14=s.regs 2 ∧
      prior v t out ∧ t.regs 0=0 ∧ t.regs 12=0 ∧
      t.mem=zeroBlocks (loaded v s sp out par) (sp+v.acc) 13

macro "prf_enter " v:term " to " dst:num " by " st:ident " count " n:num " at " sk:num key:num : tactic => `(tactic| (
  intro s sp out par pc h4 h7 h6 lo al hi ob pb wr rd
  simp [Z.s,SignHT.H.s,SignHT.H.c,SignF.S.frame,$v:term,Nat.add_assoc,inputBase,inputSize,bssEnd] at h4 lo hi wr rd
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [$dst]
  all_goals simp [prior,setRegF,loaded,Z.s,SignHT.H.s,SignHT.H.c,SignF.S.frame,h7,h6]
  all_goals repeat' apply And.intro
  all_goals first | (rw [← $st _ (Verify.seed+$n) (sp+$key),← $st _ Verify.seed (sp+$sk)]) | bv_omega
  all_goals
    simp [startMem,$v:term,Z.s,SignHT.H.s,SignHT.H.c,Serialize.pushes,spill,Verify.seed,inputBase,
      Nat.add_assoc]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals rfl))

theorem enter16 : Enter z16 := by prf_enter z16 to 0x2190f9 by store16 count 16 at 400 768
theorem enter24 : Enter z24 := by prf_enter z24 to 0x21cb99 by store24 count 24 at 720 816
theorem enter32 : Enter z32 := by prf_enter z32 to 0x220499 by store32 count 32 at 816 944
end PrfMsg
end HarnessX86.Process
