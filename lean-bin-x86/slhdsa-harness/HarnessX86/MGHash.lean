import HarnessX86.MGSeed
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

theorem hashOne (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem off)
    (o : origin≤off) (cost : off+1424≤limit)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (ix : i≤1) :
    ReachesRet image (BitVec.ofNat 64 (hashed wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ track wide u len i ∧ MemFrame s.mem u.mem (partialArea wide sp off) ∧
      (∃ k, off≤k ∧ k≤off+1424 ∧ Pool u.mem k) ∧
      outBytes u.mem (sp+digest wide) (width wide)=roundBytes wide xs i := by
  have lo := e.space.low
  have hi := e.space.high
  have lb := e.facts.min
  have ub := e.facts.max
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (seedGrow e p o (by omega) pc h4 g) ?_
  rintro t tp ⟨t4,tg,f,pt,vt⟩
  have et := partial_pass e f o
  have eq : xs.length=len := by rw [← e.value,out_len]
  have data := vt.value
  rw [eq] at data
  refine chain (hashCall wide t sp len i _ tp t4 tg (by omega) hi (et.space.wr (by omega) (by omega))
    vt.pointer (vt.len.trans eq) (by omega) (pt.wr (by omega) (by omega)) ix) ?_
  rintro u up ⟨ug,uc⟩
  obtain ⟨fw,b⟩ := suffix_ok data i
  let a := Arena.base+(off+len)
  let w := {t with mem:=suffix t.mem a len i}
  have ew : Scratch.Space sp (top wide) w.mem := et.space.pass fw (by simp;omega)
  have pw : Pool w.mem (off+len+2*len) := pt.pass fw (by simp;omega) (by simp;omega)
  have window : Stream.Window sp (off+len+2*len) (sp+digest wide) a (len+4) (width wide) w.mem :=
    ⟨lo,by omega,ew.align,ew.wr (by omega) (by omega),ew.wr (by omega) (by omega),
     by omega,by omega,pw.rd (by unfold a;omega) (by unfold a;omega),by unfold a;omega,
     by unfold a;omega,by unfold a;omega,by omega,pw,ew.rom⟩
  refine (Stream.call wide w u sp _ _ _ _ _ uc (by cases wide <;> decide) window (by omega)).mono ?_
  rintro r ⟨r4,gr,fr,⟨k,kl,ku,pk⟩,bv⟩
  have data' : outBytes w.mem a (len+4)=xs++Spec.toByte i 4 := b
  rw [data'] at bv
  refine ⟨r4,ug.pass gr,f.trans (fw.trans fr (rs'':=partialArea wide sp off) ?_)
    (fun _ _ h => ⟨h,h⟩),⟨k,by omega,by omega,pk⟩,bv⟩
  simp [partialArea,Stream.changeSet]
  intros;omega


end Sha.Mgf
end HarnessX86.Process
