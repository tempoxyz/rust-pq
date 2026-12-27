import HarnessX86.ZReady
import HarnessX86.VDecode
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

open Verify (field)
abbrev Z.treePC (v : Z) := if v.n=16 then 0x2194a4 else
  if v.n=24 then 0x21cf34 else 0x220834
abbrev Z.leafPC (v : Z) := if v.n=16 then 0x219583 else
  if v.n=24 then 0x21d013 else 0x220913
abbrev Z.formPC (v : Z) := if v.n=16 then 0x2195cf else
  if v.n=24 then 0x21d05f else 0x22095f
abbrev Z.pkPC (v : Z) := if v.n=16 then 0x219601 else
  if v.n=24 then 0x21d091 else 0x220991
abbrev Z.copyPC (v : Z) := if v.n=16 then 0x219610 else
  if v.n=24 then 0x21d0af else 0x2209af
abbrev Z.digitsPC (v : Z) := if v.n=16 then 0x21965c else
  if v.n=24 then 0x21d0fb else 0x2209fb

def cutMem (v : Z) (m : Memory) (sp ptr a k hp md : Nat) :=
  let m := if v.n=16 then m.writeLE (sp+v.s.a) 8 a else m
  let m := (m.writeLE (sp+v.s.k) 8 k).writeLE (sp+v.s.hp) 8 hp
  (m.writeLE (sp+v.s.len) 8 md).writeLE (sp+v.s.md) 8 ptr

def retain (v : Z) (s : State) (a out : Nat) :=
  (v.n≠16 → s.regs 13=BitVec.ofNat 64 a) ∧ (v.n=32 → s.regs 5=BitVec.ofNat 64 out)

def midway (v : Z) (s : State) (sp out a k h hp len md nb tree : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ retain v s a out ∧ s.regs 15=BitVec.ofNat 64 tree ∧
  s.regs 0=BitVec.ofNat 64 nb ∧ s.regs 1=BitVec.ofNat 64 (h-hp) ∧
  s.regs 2=BitVec.ofNat 64 (a*k/8) ∧ s.regs 6=BitVec.ofNat 64 (md-a*k/8) ∧
  s.regs 7=BitVec.ofNat 64 len ∧ s.regs 8=BitVec.ofNat 64 (md+nb)

def TreeField (v : Z) (a k h hp len md nb : Nat) : Prop :=
  ∀ (s : State) (sp ptr par out : Nat), s.rip=BitVec.ofNat 64 v.hm →
    s.regs 4=BitVec.ofNat 64 (sp-16) → s.regs 12=BitVec.ofNat 64 par →
    (v.n=32 → s.regs 5=BitVec.ofNat 64 out) → 16≤sp → sp+v.s.save≤2^47 →
    s.mem.accessible sp v.s.save true → par+36≤sp-16 → s.mem.accessible par 36 false →
    s.mem.readLE (par+16) 4=h → s.mem.readLE (par+24) 4=hp →
    s.mem.readLE (par+28) 4=a → s.mem.readLE (par+32) 4=k →
    s.mem.readLE (sp+v.s.ho+8) 8=ptr → s.mem.readLE (sp+v.s.ho+16) 8=len →
    ptr+len≤sp-16 → s.mem.accessible ptr len false →
    ReachesRet image (BitVec.ofNat 64 v.treePC) s fun t =>
      midway v t sp out a k h hp len md nb (field s.mem (ptr+md) nb) ∧
      t.mem=cutMem v s.mem sp ptr a k hp md

def leafRegs (v : Z) (s : State) (sp out a ptr tree leaf : Nat) :=
  s.regs 4=BitVec.ofNat 64 sp ∧ retain v s a out ∧ s.regs 15=BitVec.ofNat 64 tree ∧
  s.regs 7=BitVec.ofNat 64 leaf ∧ (v.n≠16 → s.regs 9=BitVec.ofNat 64 ptr)

def LeafField (v : Z) (a k h hp len md nb lb : Nat) : Prop :=
  ∀ (s : State) (sp ptr out T : Nat), s.rip=BitVec.ofNat 64 v.treePC →
    midway v s sp out a k h hp len md nb T → T<2^64 → sp+v.s.save≤2^47 →
    s.mem.accessible sp v.s.save true → s.mem.readLE (sp+v.s.hp) 8=hp →
    s.mem.readLE (sp+v.s.hp) 4=hp → s.mem.readLE (sp+v.s.md) 8=ptr →
    ptr+len≤sp → s.mem.accessible ptr len false →
    ReachesRet image (BitVec.ofNat 64 v.leafPC) s fun t =>
      leafRegs v t sp out a ptr (T%2^(h-hp)) (field s.mem (ptr+(md+nb)) lb) ∧ t.mem=s.mem

end PrfMsg
end HarnessX86.Process
