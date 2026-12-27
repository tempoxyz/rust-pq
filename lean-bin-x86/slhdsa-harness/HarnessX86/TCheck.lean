import HarnessX86.TConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

/-- The fixed-width vector growth code is also instantiated with the
dynamic XMSS byte count; prove the two branches at those actual sites. -/
def Check (v : H) : Prop :=
  ∀ (s : State) (sp len cap size : Nat), s.rip=BitVec.ofNat 64 v.test →
    s.regs 4=BitVec.ofNat 64 sp → s.regs v.lr=BitVec.ofNat 64 size → carried v s len →
    len≤cap → cap≤limit → 8≤size → size≤2432 → 120≤sp → sp+v.s.save ≤ 2^47 →
    s.mem.accessible (sp-120) (120+v.s.save) true →
    s.mem.readLE (sp+v.vec) 8=cap → s.mem.readLE (sp+v.vec+16) 8=len →
    ReachesRet image (BitVec.ofNat 64 (if cap<len+size then 0x208a00 else v.move)) s fun t =>
      saved s t ∧ if cap<len+size then
        t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+v.vec) ∧
        Method.reserve8.args t len size ∧ t.mem=s.mem.writeLE (sp-8) 8 v.grown
      else t.regs 4=BitVec.ofNat 64 sp ∧ t.regs v.old=BitVec.ofNat 64 len ∧ t.mem=s.mem

def cacheM (v : H) (sp ptr : Nat) (m : Memory) :=
  if v.n=32 then m.writeLE (sp+v.cache) 8 ptr else m

def Grown (v : H) : Prop :=
  ∀ (s : State) (sp ptr len : Nat), s.rip=BitVec.ofNat 64 v.grown → s.regs 4=BitVec.ofNat 64 sp →
    sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    s.mem.readLE (sp+v.vec+8) 8=ptr → s.mem.readLE (sp+v.vec+16) 8=len →
    ReachesRet image (BitVec.ofNat 64 v.move) s fun t =>
      saved s t ∧ t.regs 4=BitVec.ofNat 64 sp ∧ t.regs v.old=BitVec.ofNat 64 len ∧
      t.mem=cacheM v sp ptr s.mem

macro "ht_check " v:term " to " pc0:num miss:num : tactic => `(tactic| (
  intro s sp len cap n pc h4 hl old le lc sm mx lo hi hw cc ln
  simp [carried,limit,H.lr,SignTree.M.q,SignTree.M.v,H.c,H.s,$v:term,Nat.add_assoc] at hl old hi hw lc cc ln ⊢
  janus64_run until [$pc0,0x208a00,$miss]
  all_goals
    by_cases need : cap<len+n
    all_goals
      first | (rw [ite_eq_left need];apply ReachesRet.done rfl)
            | (rw [ite_eq_right need];apply ReachesRet.done rfl)
            | omega
      all_goals simp [saved,setRegF,need,h4,Method.args,hl,old] <;> try bv_omega))

macro "ht_loaded " v:term " to " pc0:num : tactic => `(tactic| (
  intro s sp ptr len pc h4 hi hw hp hl
  have small : ptr<2^64 := by rw [← hp];exact readLE_lt ..
  simp [H.c,H.s,$v:term,Nat.add_assoc] at hi hw hp hl
  janus64_run until [$pc0]
  all_goals simp [saved,setRegF,cacheM,h4,hp,hl,Nat.mod_eq_of_lt (show ptr<18446744073709551616 from small)]))

theorem check16 : Check h16 := by ht_check h16 to 0x219f54 0x219f71
theorem grown16 : Grown h16 := by ht_loaded h16 to 0x219f54
theorem check24 : Check h24 := by ht_check h24 to 0x21dae6 0x21db03
theorem grown24 : Grown h24 := by ht_loaded h24 to 0x21dae6
theorem check32 : Check h32 := by ht_check h32 to 0x2213fd 0x22141b
theorem grown32 : Grown h32 := by ht_loaded h32 to 0x2213fd

end SignHT
end HarnessX86.Process
