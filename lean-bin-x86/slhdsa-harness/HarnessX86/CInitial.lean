import HarnessX86.CFront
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
variable {ds : List Nat}

abbrev C.layerIn (r : C) := if r.n=16 then 14 else 13
abbrev C.leafIn (r : C) := if r.n=16 then 13 else 14
abbrev C.msg (r : C) := if r.n=16 then 416 else if r.n=24 then 480 else 752
abbrev C.digits (r : C) : Digits.D := if r.n=16 then Digits.d16 else if r.n=24 then Digits.d24 else Digits.d32

def fixedStart (r : C) (z : Args) (s : State) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs r.ar=BitVec.ofNat 64 (z.sp+r.aa) ∧
  s.regs 15=BitVec.ofNat 64 z.tree

def Header (r : C) (z : Args) (s : State) :=
  fixedStart r z s ∧ s.regs r.layerIn = BitVec.ofNat 64 z.layer ∧
  (r.n≠32 → s.regs r.leafIn=BitVec.ofNat 64 z.kp) ∧
  (r.n=32 → s.mem.readLE (z.sp+r.leaf) 8=z.kp)

def openM (r : C) (z : Args) (m : Memory) (dp : Nat) :=
  let a := z.sp+r.v.chain.d
  let m := ((m.writeLE a 8 0).writeLE (a+8) 8 1).writeLE (a+16) 8 0
  let m := m.writeLE (z.sp+r.total) 8 r.wlen
  let m := if r.n=32 then m else m.writeLE (z.sp+r.leaf) 8 z.kp
  let m := (m.writeLE (z.sp+r.layer) 8 z.layer).writeLE (z.sp+r.tab) 8 dp
  let m := (m.writeLE (z.sp+r.ld) 4 (revBytesNat 4 z.layer)).writeLE (z.sp+r.tr) 8 (revBytesNat 8 z.tree)
  (m.writeLE (z.sp+r.kp) 4 (revBytesNat 4 z.kp)).writeLE (z.sp+r.v.chain.cache) 8 1

def Start (r : C) : Prop :=
  ∀ (s : State) (z : Args) (dp : Nat), s.rip = BitVec.ofNat 64 r.header →
    Header r z s → dp<2^47 → z.layer<2^32 → z.kp<2^32 → z.tree<2^64 →
    z.sp+r.v.save ≤ 2^47 → s.mem.accessible z.sp r.v.save true →
    s.mem.readLE (z.sp+r.delta+16) 8=r.wlen → s.mem.readLE (z.sp+r.delta+8) 8=dp →
    ReachesRet image (BitVec.ofNat 64 r.row) s fun t =>
      Row r z t 0 ∧ t.regs 6=0 ∧ kept s t ∧ t.mem=openM r z s.mem dp

macro "sc_initialize " v:term " to " hd:num empty:num : tactic => `(tactic| (
  rintro s z dp pc ⟨⟨h4,ha,ht⟩,hl,hk,kp⟩ bl ly kp32 tr hi wr total ptr
  simp [$v:term,C.layerIn,C.leafIn,C.wlen,Nat.add_assoc] at ha hl hk kp hi wr total ptr
  janus64_run until [$hd,$empty]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals first
  | omega
  | simp [Row,kept,setRegF,openM,ha,ht,hl,h4,hk,kp,C.wlen,Nat.add_assoc,
      Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show z.kp<4294967296 from kp32),
      Nat.mod_eq_of_lt (by omega : z.layer<18446744073709551616),Nat.mod_eq_of_lt tr,
      Nat.mod_eq_of_lt (by omega : z.kp<18446744073709551616),Nat.mod_eq_of_lt (by omega : dp<18446744073709551616)]
    all_goals rw [Nat.mod_eq_of_lt (show revBytesNat 4 z.layer < 4294967296 from rev_bound _ _),
      Nat.mod_eq_of_lt (show revBytesNat 4 z.kp < 4294967296 from rev_bound _ _)]))

theorem start16 : Start c16 := by sc_initialize c16 to 0x219996 0x219dda
theorem start24 : Start c24 := by sc_initialize c24 to 0x21d460 0x21d92c
theorem start32 : Start c32 := by sc_initialize c32 to 0x220d7f 0x221252

end SignChain
end HarnessX86.Process
