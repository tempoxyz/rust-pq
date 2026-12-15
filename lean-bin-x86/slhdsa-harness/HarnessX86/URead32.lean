import HarnessX86.UTwo
import HarnessX86.ULast
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem gather32 (sp a k : Nat) (hi : i+2*k=66)
    (pc : s.rip=0x217b00#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h14 : s.regs 14=BitVec.ofNat 64 (a+86))
    (h13 : s.regs 13=BitVec.ofNat 64 (32*i))
    (hs : sp+2432≤2^47) (ha : a+4288≤2^47) (ne : sp+2432≤a ∨ a+4288≤sp)
    (hw : s.mem.accessible sp 2432 true) (hr : s.mem.accessible a 4288 false) :
    ReachesRet image 0x217b4a s fun t =>
      Still s t ∧ MemFrame s.mem t.mem [(sp+150+32*i,sp+2294)] ∧
      outBytes t.mem (sp+150+32*i) (32*(2*k+1))=values s.mem a 32 i (2*k+1) := by
  induction k generalizing i s with
  | zero =>
    have eq : i=66 := by omega
    subst i
    rw [show sp+150+32*66=sp+2262 by omega]
    exact lastSingle s sp a pc h4 h14 h13 hs ha hw hr
  | succ k ih =>
    refine chain (two s sp a i pc h4 h14 h13 (by omega) hs ha ne hw hr) ?_
    rintro t tp ⟨t14,t13,r,mt⟩
    obtain ⟨f,b⟩ := pair_out s.mem (sp+150+32*i) a i
    rw [← mt] at f b
    refine (ih (i:=i+2) (by omega) tp (r.1.trans h4) t14 t13
      ((f.accessible _ _ _).trans hw) ((f.accessible _ _ _).trans hr)).mono ?_
    rintro u ⟨r',g,c⟩
    refine ⟨r.trans r',f.trans g (by simp;intros;omega),?_⟩
    rw [show 2*(k+1)+1=2+(2*k+1) by omega,Nat.mul_add,out_join,
      show sp+150+32*i+32*2=sp+150+32*(i+2) by omega,
      bytes_frame g _ _ (by simp;omega),b,c,
      vals_pass f (by simp;omega) (by decide) (by omega),vals_add _ _ _ i 2 (2*k+1)]

end Sha.Thash
end HarnessX86.Process
