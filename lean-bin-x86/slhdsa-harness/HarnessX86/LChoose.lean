import HarnessX86.LPending
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

def tree16 (m : Memory) (z : Args) (i idx : Nat) :=
  let m := m.writeLE (z.sp+112) 4 z.layer
  let m := m.writeLE (z.sp+104) 8 z.tree
  let m := m.writeLE (z.sp+116) 8 2
  let m := m.writeLE (z.sp+124) 4 (i+1)
  m.writeLE (z.sp+128) 4 (idx/2)

def child16 (z : Args) (i idx : Nat) : SmallPair.Args :=
  let b := sibling l16 z i
  ⟨z.sp-360,z.sp+40,z.seed,z.sp+104,
    if idx%2=0 then z.sp+16 else b, if idx%2=0 then b else z.sp+16⟩

theorem tree16_ok (e : Env l16 z m pk) (hi : i<z.hp) (hj : idx<2^32) :
    MemFrame m (tree16 m z i idx) [(z.sp+104,z.sp+132)] ∧
    adrs (tree16 m z i idx) (z.sp+104)=parent z i (idx/2) := by
  have ly := e.layer
  have ht := e.tree
  have hh := e.height.2
  unfold tree16
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  simp (disch:=omega) only [adrs,parent,Nat.add_assoc,Nat.reduceAdd,readLE_writeLE_disjoint,
    readLE_writeLE_self,Nat.mod_eq_of_lt,Janus.Arm64.Memory.readLE_writeLE_inside]
  rw [Nat.sub_self,show z.sp+120-(z.sp+116)=4 by omega] <;> rfl

theorem choose16 (s : State) (z : Args) (i idx : Nat) (pc : s.rip=0x20abe3#64)
    (r : pathRegs l16 z s i idx) (hi : i<z.hp) (hh : z.hp≤9) (jb : idx<2^32)
    (lo : 360≤z.sp) (top : z.sp+4468≤2^47) (ly : z.layer<2^32)
    (hw : s.mem.accessible (z.sp-8) 4476 true)
    (ctx : s.mem.readLE (z.sp+4448) 8=z.seed) (tree : s.mem.readLE (z.sp+4456) 8=z.tree)
    (layer : s.mem.readLE (z.sp+4464) 4=z.layer) :
    ReachesRet image 0x20b0e0#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ SmallPair.Registers (child16 z i idx) t ∧
      pending l16 z t i idx ∧ t.mem=(tree16 s.mem z i idx).writeLE (z.sp-8) 8 0x20abcd := by
  simp [pathRegs,Shape.n,Shape.l,l16,Keys.q16,Keys.Variant.l,Keys.Variant.n,Portable.b16] at r
  obtain ⟨h4,h15,h3,h14,h12,h13⟩ := r
  janus64_run until [0x20b0e0,0x20ac5e]
  all_goals try bv_omega
  all_goals
    simp only [Recovery.testEven] at hbr
    simp [SmallPair.Registers,child16,sibling,pending,Shape.n,Shape.l,l16,Keys.q16,Keys.Variant.l,
      Keys.Variant.n,Portable.b16,tree16,setRegF,h3,h12,h13,h15,hbr,Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show idx<4294967296 from jb),
      Nat.mod_eq_of_lt (show i+1<4294967296 by omega),Nat.mod_eq_of_lt (show idx/2<4294967296 by omega)]
    repeat' apply And.intro
    all_goals first | rfl | bv_omega

end Sha.Recover
end HarnessX86.Process
