import HarnessX86.LBlock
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

theorem choose24 (s : State) (z : Args) (i idx : Nat)
    (pc : s.rip=0x21115e#64) (r : pathRegs l24 z s i idx)
    (bk : pathBook l24 z s.mem) (hi : i<z.hp) (hh : z.hp≤9) (jb : idx<2^32)
    (lo : 1400≤z.sp) (top : z.sp+4516≤2^47) (ly : z.layer<2^32)
    (hw : s.mem.accessible (z.sp-8) 4524 true)
    (ctx : s.mem.readLE (z.sp+4496) 8=z.seed) (layer : s.mem.readLE (z.sp+4512) 4=z.layer)
    (sh : sibling l24 z i+24≤2^47)
    (away : sibling l24 z i+24≤z.sp-3880 ∨ z.sp+4516≤sibling l24 z i)
    (rd : s.mem.accessible (sibling l24 z i) 24 false) :
    ReachesRet image 0x211600#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+40) ∧
      t.regs 6=BitVec.ofNat 64 z.seed ∧ t.regs 2=BitVec.ofNat 64 (z.sp+152) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧ pending l24 z t i idx ∧
      t.mem=(prepared24 s z i idx).writeLE (z.sp-8) 8 0x211132 := by
  simp [pathRegs,pathBook,sibling,Shape.n,Shape.l,Shape.sigLen,l24,Keys.q24,Keys.Variant.l,
    Keys.Variant.n,Portable.b24] at r bk sh away rd
  obtain ⟨h4,h3,h15,h14,h12,h13⟩ := r
  obtain ⟨_,tree,keep⟩ := bk
  janus64_run until [0x211600,0x211234]
  all_goals try (exfalso;rw [keep.2] at hbr;omega)
  all_goals
    simp only [Recovery.testEven] at hbr
    simp [pending,sibling,Shape.n,Shape.l,l24,Keys.q24,Keys.Variant.l,
      Keys.Variant.n,Portable.b24,prepared24,shadow,Tree.parentBytes,Tree.zero24,
      putBoth,putNode,putSibling,hbr,setRegF,h3,h15,h12,h13,h14,Nat.add_assoc,
      Nat.shiftRight_eq_div_pow,reverse4,Nat.mod_eq_of_lt (show idx<4294967296 from jb),
      Nat.mod_eq_of_lt (show idx/2<4294967296 by omega),Nat.mod_eq_of_lt (show i+1<4294967296 by omega)]
    repeat' apply And.intro
    all_goals first | rfl | (bv_omega;done) | skip

end Sha.Recover
end HarnessX86.Process
