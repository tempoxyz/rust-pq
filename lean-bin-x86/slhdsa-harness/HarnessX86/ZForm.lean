import HarnessX86.ZParse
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

def core (v : Z) (s : State) (sp out a ptr tree leaf : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ retain v s a out ∧ s.regs 15=BitVec.ofNat 64 tree ∧
  s.regs v.s.leafReg=BitVec.ofNat 64 leaf ∧ (v.n≠16 → s.regs 9=BitVec.ofNat 64 ptr)

def address (v : Z) (m : Memory) (sp tree leaf : Nat) :=
  let a := sp+v.s.ad
  let m := (m.writeLE (a+8) 8 0x300000000).writeLE a 8 tree
  (m.writeLE (a+16) 4 leaf).writeLE (a+20) 8 0

def Form (v : Z) : Prop :=
  ∀ (s : State) (sp out a ptr T L : Nat), s.rip=BitVec.ofNat 64 v.formPC →
    postMask v s sp out a ptr T L → bssEnd+4096≤sp → sp%16=0 → sp+v.s.save≤2^47 →
    s.mem.accessible sp v.s.save true → s.mem.accessible inputBase inputSize false →
    T<2^64 → L<2^32 →
    ReachesRet image (BitVec.ofNat 64 v.copyPC) s fun t =>
      core v t sp out a ptr T L ∧
      t.mem=copyMem (address v s.mem sp T L) (sp+v.s.pk) v.pub v.n

theorem restoreLeaf (L : Nat) (h : L<2^32) :
    BitVec.ofNat 64 L <<< 32 >>> 32=BitVec.ofNat 64 L := by
  rw [show (32 : Nat)=64-32 by decide,Verify.maskTrim L 32 (by omega) (by decide), Nat.mod_eq_of_lt h]

macro "prf_form " dst:num " by " st:ident " at " loc:num : tactic => `(tactic| (
  rintro s sp out a ptr T L pc ⟨h4,⟨hr,ho⟩,ht,hl,src⟩ lo al top wr rd tb lb
  have eq := restoreLeaf L lb
  have align : ∀ j : Nat, (sp+j)%16=j%16 := by intro j;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp [SignF.S.leafReg,bssEnd,inputBase,inputSize] at hr ho hl src lo top wr rd
  janus64_run [align,al,eq] until [$dst]
  all_goals try apply ReachesRet.done rfl
  all_goals
    simp [core,retain,SignF.S.leafReg,setRegF,h4,hr,ho,ht,hl,src,eq,
      Nat.mod_eq_of_lt (show T<18446744073709551616 from tb),Nat.mod_eq_of_lt (show L<4294967296 from lb)]
    rw [← $st _ _ (sp+$loc)]
    simp [address,Z.pub,Verify.seed,inputBase,Nat.add_assoc]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals rfl))

theorem form16 : Form z16 := by prf_form 0x219610 by store16 at 144
theorem form24 : Form z24 := by prf_form 0x21d0af by store24 at 432
theorem form32 : Form z32 := by prf_form 0x2209af by store32 at 480
end PrfMsg
end HarnessX86.Process
