import HarnessX86.Serialize
import HarnessX86.SignHt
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
variable {out src n : Nat}
open Serialize (J)
variable {j0 : J} {q : SignF.Input} {caller : State} {ra : Nat}

def Arrange (v : H) (j0 : J) (slot : Nat) : Prop :=
  ∀ (s : State) (sp fl fp hl hp out : Nat), s.rip=BitVec.ofNat 64 v.done →
    s.regs 4=BitVec.ofNat 64 sp → s.regs 3=BitVec.ofNat 64 fl →
    s.regs v.old=BitVec.ofNat 64 hl → (v.n=32 → s.regs 5=BitVec.ofNat 64 out) →
    sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true → hp<2^47 →
    s.mem.readLE (sp+v.vec+8) 8=hp → s.mem.readLE (sp+v.fs) 8=fp → s.mem.readLE (sp+v.s.out) 8=out →
    ReachesRet image (BitVec.ofNat 64 j0.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ Serialize.live j0.pre ⟨sp,fl,fp,hl,hp,out⟩ t ∧
      t.mem=s.mem.writeLE (sp+slot) 8 hp

macro "js_arrange " v:term " to " dst:num : tactic => `(tactic| (
  intro s sp fl fp hl hp out pc h4 h3 old dest top wr small pt fs write
  simp [$v:term,H.s,H.c,Nat.add_assoc] at old dest top wr pt fs write
  janus64_run until [$dst]
  all_goals simp [Serialize.live,Serialize.reg,setRegF,h3,old,dest,fs,
    Nat.mod_eq_of_lt (by omega : hp<18446744073709551616)]))

theorem arrange16 : Arrange h16 Serialize.k16 40 := by js_arrange h16 to 0x21973f
theorem arrange24 : Arrange h24 Serialize.k24 8 := by js_arrange h24 to 0x21d1e8
theorem arrange32 : Arrange h32 Serialize.k32 0 := by js_arrange h32 to 0x220afc

structure Join (v : H) (j0 : J) (slot : Nat) : Prop where
  code : Serialize.Code j0
  prepare : Arrange v j0 slot
  matchSize : j0.n=v.n ∧ j0.save=v.s.save ∧ j0.r=v.s.r ∧ slot+8≤v.s.save
  facts : ∀ (m : Memory) (sp fl fp hl hp out : Nat),
    m.readLE (sp+v.fs) 8=fp → m.readLE (sp+v.s.out) 8=out → hp<2^47 →
    Serialize.fields j0 ⟨sp,fl,fp,hl,hp,out⟩ (m.writeLE (sp+slot) 8 hp) ∧
    Outside (sp+v.s.r) v.n [(sp+slot,sp+slot+8)]

macro "js_join " c:term " by " a:term : tactic => `(tactic| (
  refine ⟨$c,$a,by decide,?_⟩
  intro m sp fl fp hl hp out fs write top
  simp [Serialize.fields,Serialize.slot,H.s,H.c] at fs write ⊢
  repeat' apply And.intro
  all_goals repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  all_goals first | assumption | omega))

theorem join16 : Join h16 Serialize.k16 40 :=
  by js_join Serialize.code_k16 by arrange16
theorem join24 : Join h24 Serialize.k24 8 :=
  by js_join Serialize.code_k24 by arrange24
theorem join32 : Join h32 Serialize.k32 0 :=
  by js_join Serialize.code_k32 by arrange32
end SignHT
end HarnessX86.Process
