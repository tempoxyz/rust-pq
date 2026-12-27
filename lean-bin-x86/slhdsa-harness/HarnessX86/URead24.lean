import HarnessX86.UThree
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

theorem gather24 (sp a k : Nat) (h : 0<k) (hi : i+3*k=51)
    (pc : s.rip=0x2112d0#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h14 : s.regs 14=BitVec.ofNat 64 (a+64*i+150))
    (h0 : s.regs 0=BitVec.ofNat 64 (70+24*i))
    (hs : sp+2440≤2^47) (ha : a+4288≤2^47) (ne : sp+2440≤a ∨ a+4288≤sp)
    (hw : s.mem.accessible sp 2440 true) (hr : s.mem.accessible a 4288 false) :
    ReachesRet image 0x211324 s fun t =>
      Still s t ∧ t.regs 13=s.regs 13 ∧ MemFrame s.mem t.mem [(sp+158+24*i,sp+1382)] ∧
      outBytes t.mem (sp+158+24*i) (24*(3*k))=values s.mem a 24 i (3*k) := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    refine chain (three s sp a i pc h4 h14 h0 (by omega) hs ha ne hw hr) ?_
    rintro t tp ⟨t14,t0,r,t13,mt⟩
    obtain ⟨f,b⟩ := triple_out s.mem (sp+158+24*i) a i
    rw [← mt] at f b
    by_cases eq : i+3=51
    · rw [ite_eq_left eq] at tp
      refine ReachesRet.done tp ⟨r,t13,f.mono (by simp;intros;omega),?_⟩
      rw [show k=0 by omega];exact b
    · rw [ite_eq_right eq] at tp
      refine (ih (by omega) (i:=i+3) (by omega) tp (r.1.trans h4) t14 t0
        ((f.accessible _ _ _).trans hw) ((f.accessible _ _ _).trans hr)).mono ?_
      rintro u ⟨r',u13,g,c⟩
      refine ⟨r.trans r',u13.trans t13,f.trans g (by simp;intros;omega),?_⟩
      rw [show 3*(k+1)=3+3*k by omega,Nat.mul_add,out_join,
        show sp+158+24*i+24*3=sp+158+24*(i+3) by omega,
        bytes_frame g _ _ (by simp;omega),b,c,
        vals_pass f (by simp;omega) (by decide) (by omega),vals_add]

end Sha.Thash
end HarnessX86.Process
