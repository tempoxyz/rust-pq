import HarnessX86.TLoop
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

def header (v : H) (m : Memory) (sp : Nat) :=
  let d := sp+v.vec
  ((m.writeLE d 8 0).writeLE (d+8) 8 1).writeLE (d+16) 8 0

def fill (v : H) (m : Memory) (sp d ptr L : Nat) :=
  let a := copyMem (header v m sp) (sp+v.msg) (sp+v.s.root) v.n
  let b := a.writeLE (sp+v.depth) 4 d
  if v.n=32 then (b.writeLE (sp+v.c.leaf) 8 L).writeLE (sp+v.cache) 8 1
  else b.writeLE (sp+v.fs) 8 ptr

def Begin (v : H) : Prop :=
  ∀ (s : State) (sp par T L d ptr size out : Nat), s.rip=BitVec.ofNat 64 v.s.ht →
    s.regs 4=BitVec.ofNat 64 (sp-32) → SignF.resume v.s s T L par ptr size out →
    32≤sp → sp%16=0 → sp+v.s.save≤2^47 → par+36≤2^47 → L<2^32 → 0<d → d≤22 → ptr<2^47 →
    s.mem.accessible sp v.s.save true → s.mem.accessible par 36 false → s.mem.readLE (par+20) 4=d →
    ReachesRet image (BitVec.ofNat 64 v.c.beginLayer) s fun t =>
      SignChain.In v.c ⟨sp,0,T,L⟩ t 0 ∧ t.regs 3=BitVec.ofNat 64 size ∧
      t.mem=fill v s.mem sp d ptr L

macro "ht_begin " v:term " to " rowPc:num empty:num " by " st:ident " from " src:num " at " dst:num : tactic => `(tactic| (
  rintro s sp par T L d ptr size out pc h4 ⟨ht,hl,hp,h3,h5⟩ lo al hi pp ll dl dh ub wr rd dep
  simp [$v:term,H.s,H.c,SignF.S.leafReg,SignChain.C.beginLayer] at hl h5 hi wr ⊢
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  have eq : BitVec.ofNat 64 (sp-32) + 32#64 = BitVec.ofNat 64 sp := by bv_omega
  janus64_run [align,al,eq] until [$rowPc,$empty]
  all_goals try apply ReachesRet.done rfl
  all_goals first | omega | (simp [SignChain.In,SignChain.fixedStart,SignChain.C.leafIn,
    SignChain.C.msg,fill,H.s,H.c,H.msg,SignF.S.root,setRegF,ht,h3,h5,hl,hp,eq,Nat.add_assoc,
    Nat.mod_eq_of_lt (by omega : d<4294967296),Nat.mod_eq_of_lt (by omega : L<18446744073709551616),
    Nat.mod_eq_of_lt (by omega : ptr<18446744073709551616)])
  all_goals
    repeat' apply And.intro
    all_goals first
      | bv_omega
      | (rw [← $st (header $v s.mem sp) (sp+$src) (sp+$dst)])
      | (rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self];omega)
  all_goals
    simp only [header,$v:term,Nat.add_assoc,Nat.reduceAdd]
    repeat rw [readLE_writeLE_disjoint _ _ (by omega)]))

theorem begin16 : Begin h16 := by ht_begin h16 to 0x219913 0x219732 by store16 from 808 at 416
theorem begin24 : Begin h24 := by ht_begin h24 to 0x21d3d8 0x21d1db by store24 from 864 at 480
theorem begin32 : Begin h32 := by ht_begin h32 to 0x220cf3 0x220af0 by store32 from 984 at 752

end SignHT
end HarnessX86.Process
