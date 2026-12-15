import HarnessX86.MGRound
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

theorem roundsSize (wide : Bool) (wi : 8≤want) (hw : want≤64) :
    rounds wide want=(if width wide<want then 2 else 1) ∧ want≤width wide*rounds wide want := by
  cases wide <;> simp [rounds,Stream.width] <;> split <;> omega

theorem run (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len 0) (v : Vec s.mem (sp+acc wide) 1 0 origin [])
    (l : s.mem.readLE (sp+24) 8=want) (wi : 8≤want) (hw : want≤64) :
    ReachesRet image (BitVec.ofNat 64 (tailPC wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem u.mem (bodyArea wide sp origin) ∧
      (wide=true → u.regs 1=BitVec.ofNat 64 want) ∧
      ∃ addr last, origin≤last ∧ last≤origin+3104 ∧ u.regs (outReg wide)=BitVec.ofNat 64 addr ∧
        Pool u.mem last ∧ Vec u.mem (sp+acc wide) addr (width wide*rounds wide want)
          last (chunks wide xs (rounds wide want)) := by
  have room := e.facts.budget
  have r := (roundsSize wide wi hw).1
  refine chain (one e p (Nat.le_refl _) (by omega) pc h4 g (by decide) v l hw) ?_
  rintro t tp ⟨t4,tg,f,tr,⟨a,k,kl,ku,ta,pt,vt⟩⟩
  simp only [Nat.zero_add,Nat.mul_one] at tp
  by_cases h : width wide<want
  · rw [ite_eq_left h] at tp r
    refine chain (one (e.pass f) pt kl (by omega) tp t4 tg (by decide) vt
      ((fixedLen e f).1.trans l) hw) ?_
    rintro u up ⟨u4,_,fu,ur,⟨b,j,jl,ju,ub,pu,vu⟩⟩
    have h2 : ¬width wide*(0+1+1)<want := by have := width_ok wide;omega
    rw [ite_eq_right h2] at up
    rw [r]
    exact ReachesRet.done up ⟨u4,f.trans fu (fun _ _ o => ⟨o,o⟩),ur,b,j,jl,by omega,ub,pu,vu⟩
  · rw [ite_eq_right h] at tp r
    rw [r]
    exact ReachesRet.done tp ⟨t4,f,tr,a,k,kl,by omega,ta,pt,vt⟩

def outcome (wide : Bool) (sp d origin : Nat) :=
  [(sp-1816,sp+top wide),(d,d+24),(Arena.base+origin,cursor+8)]

def result (wide : Bool) (sp d origin want : Nat) (xs : Bytes) (m m1 : Memory) :=
  MemFrame m m1 (outcome wide sp d origin) ∧
  ∃ off,origin≤off ∧ off+want≤origin+4096 ∧ Pool m1 (off+want) ∧
    Vec m1 d (Arena.base+off) want (off+want) (Spec.mgf1 (sha wide) (width wide) xs want)


end Sha.Mgf
end HarnessX86.Process
