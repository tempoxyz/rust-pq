import HarnessX86.ZForm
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

def digitMem (v : Z) (m : Memory) (sp out a L : Nat) :=
  let d := sp+v.s.tmp
  let m := ((m.writeLE d 8 0).writeLE (d+8) 8 4).writeLE (d+16) 8 0
  let m := m.writeLE (sp+v.s.a4) 4 a
  let m := if v.n=32 then (m.writeLE (sp+v.s.out) 8 out).writeLE (sp+v.s.a) 8 a else m
  let m := m.writeLE (sp+v.s.kp) 8 L
  let m := if v.n=24 then m.writeLE (sp+v.s.a) 8 a else m
  m.writeLE (sp+v.s.b.maskAt) 4 (2^a-1)

def Digits (v : Z) : Prop :=
  ∀ (s : State) (sp out a k ptr md T L : Nat), s.rip=BitVec.ofNat 64 v.digitsPC →
    core v s sp out a ptr T L → sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    s.mem.readLE (sp+v.s.k) 8=k → (v.n=16 → s.mem.readLE (sp+v.s.a) 8=a) →
    0<a → a≤14 → 0<k → k≤35 → out<2^47 → L<2^32 →
    ReachesRet image (BitVec.ofNat 64 v.s.b.head) s fun t =>
      BaseB.Head v.s.b ⟨sp,a,k,ptr,md,BitVec.ofNat 64 T⟩ t 0 0 0 0 4 ∧
      t.mem=digitMem v s.mem sp out a L

theorem mask32Eq : ∀ a : Nat, a≤14 → ~~~(4294967295#32 <<< a)=BitVec.ofNat 32 (2^a-1) := by
  decide +kernel

macro "prf_digits " hd:num " or " zero:num : tactic => `(tactic| (
  rintro s sp out a k ptr md T L pc ⟨h4,⟨hr,ho⟩,ht,hl,src⟩ hi wr trees aa positive small pos big ob lb
  simp [SignF.S.leafReg] at hr ho hl src hi wr trees aa
  have aand : a &&& 31=a := by rw [show 31=2^5-1 by decide,Nat.and_two_pow_sub_one_eq_mod];omega
  have am : a%4294967296=a := by omega
  have sh : a%32=a := by omega
  have low := mask32Eq a small
  have val := Nat.pow_le_pow_right (by decide : 0<2) small
  janus64_run [aand,am,sh,low] until [$hd,$zero]
  all_goals try (exfalso;omega)
  all_goals try apply ReachesRet.done rfl
  all_goals
    refine ⟨⟨⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
    all_goals try (simp [BaseB.Args.mask,digitMem,SignF.S.tmp,setRegF,ht,h4,hr,ho,hl,src,am,sh,aand,low,
      Nat.add_assoc,Nat.mod_eq_of_lt (show out<18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show L<18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show a<18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show 2^a-1<4294967296 by omega)])
    all_goals bv_omega))

theorem digits16 : Digits z16 := by prf_digits 0x219891 or 0x2196a3
theorem digits24 : Digits z24 := by prf_digits 0x21d35a or 0x21d13f
theorem digits32 : Digits z32 := by prf_digits 0x220c67 or 0x220a49
end PrfMsg
end HarnessX86.Process
