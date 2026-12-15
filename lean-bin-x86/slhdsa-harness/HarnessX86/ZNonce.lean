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

def AtNonce (v : Z) (s : State) (i : Nat) :=
  s.regs 12=BitVec.ofNat 64 (2^64-v.n+i)

def Step (v : Z) : Prop :=
  ∀ (s : State) (sp i pos : Nat), s.rip=BitVec.ofNat 64 v.neg →
    s.regs 4=BitVec.ofNat 64 sp → AtNonce v s i → s.regs 0=BitVec.ofNat 64 pos →
    i<v.n → pos<135 → sp+v.acc+208≤2^47 → s.mem.accessible (sp+v.acc) 208 true →
    s.mem.accessible v.nonce v.n false → s.mem.readLE (sp+v.acc+200) 8=pos →
    ReachesRet image (BitVec.ofNat 64 (if i+1=v.n then v.negEnd else v.neg)) s fun t =>
      t.regs 0=BitVec.ofNat 64 (pos+1) ∧ AtNonce v t (i+1) ∧ held 12 s t ∧
      t.mem=feedAt s.mem (sp+v.acc) pos (s.mem.bytes (v.nonce+i))

macro "prf_step " v:ident n:num " at " hd:num " to " dst:num " or " full:num err:num " base " b:num " bias " neg:num : tactic => `(tactic| (
  intro s sp i pos pc h4 idx h0 hi hp top wr rd hm
  simp [AtNonce,$v:term,Z.nonce,Verify.seed,inputBase,Nat.add_assoc] at idx hi top wr rd hm
  have hand := and_m8 pos (by omega)
  have addr : BitVec.ofNat 64 ($neg+i)+BitVec.ofNat 64 ($b+$n)=BitVec.ofNat 64 ($b+i) := by bv_omega
  simp only [Nat.reduceAdd] at addr
  janus64_run [addr] until [$hd,$dst,$full,$err]
  all_goals
    first | rw [ite_eq_left (by omega : i+1=$n)] | rw [ite_eq_right (by omega : i+1≠$n)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,?_⟩
    · intro r hr ne
      simp [setRegF,ne,show r≠0 by omega,show r≠1 by omega,show r≠2 by omega]
    · simp only [feedAt,xorAt,hand,zextFeed,show pos*8%64=8*(pos%8) by omega,
        $v:term,Z.nonce,Verify.seed,inputBase,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])))

theorem step16 : Step z16 := by
  prf_step z16 16 at 0x219175 to 0x2191d3 or 0x2191bb 0x219ff0 base 0x1228dfa bias 18446744073709551600
theorem step24 : Step z24 := by
  prf_step z24 24 at 0x21cc15 to 0x21cc73 or 0x21cc5b 0x21cd48 base 0x1228e1a bias 18446744073709551592
theorem step32 : Step z32 := by
  prf_step z32 32 at 0x220515 to 0x220573 or 0x22055b 0x220648 base 0x1228e3a bias 18446744073709551584
end PrfMsg
end HarnessX86.Process
