import HarnessX86.MGStore
import HarnessX86.MGAccumulate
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

theorem store_ok (e : Scratch.Space sp (top wide) m) (p : Pool m off)
    (v : Vec m (sp+acc wide) ptr (width wide*(i+1)) off (chunks wide xs i))
    (hd : outBytes m (sp+digest wide) (width wide)=roundBytes wide xs i) (l : Arena.base+origin≤ptr) :
    let u := store wide m sp ptr (width wide*i)
    MemFrame m u (bodyArea wide sp origin) ∧ Pool u off ∧
    Vec u (sp+acc wide) ptr (width wide*(i+1)) off (chunks wide xs (i+1)) := by
  intro u
  have lo := e.low
  have hi := e.high
  have hw := width_ok wide
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  have pos : 0<width wide*(i+1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨_,_,pu⟩ := v.right p pos
  rw [Nat.mul_succ] at pu
  obtain ⟨f,b⟩ := Scratch.scatter_ok wide m (ptr+width wide*i) (sp+digest wide)
  let a := Scratch.scatter wide m (ptr+width wide*i) (sp+digest wide)
  have eq : outBytes a ptr (width wide*i+width wide)=chunks wide xs (i+1) := by
    have val0 := v.value
    rw [chunkLen] at val0
    rw [more,out_join]
    unfold a;rw [b,hd,bytes_frame f _ _ (by simp),val0]
  have va := v.frame f (by simp;omega) (by rw [chunkLen];simp)
  obtain ⟨g,pa,va'⟩ := completed (e.pass f (by simp;omega)) (p.pass f (by simp;omega) (by simp;omega))
    (by omega) (by omega) va pos eq (by rw [chunkLen,Nat.mul_succ]) (by rw [Nat.mul_succ];omega)
  exact ⟨f.trans g (by simp [bodyArea,partialArea];intros;omega),pa,va'⟩

theorem one (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem off)
    (o : origin≤off) (cost : off+1552≤limit)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (ix : i≤1)
    (v : Vec s.mem (sp+acc wide) ptr (width wide*i) off (chunks wide xs i))
    (l : s.mem.readLE (sp+24) 8=want) (wi : want≤64) :
    ReachesRet image (BitVec.ofNat 64 (if width wide*(i+1)<want then header wide else tailPC wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ track wide u len (i+1) ∧ MemFrame s.mem u.mem (bodyArea wide sp origin) ∧
      (wide=true → u.regs 1=BitVec.ofNat 64 want) ∧
      ∃ addr last,origin≤last ∧ last≤off+1552 ∧ u.regs (outReg wide)=BitVec.ofNat 64 addr ∧ Pool u.mem last ∧
        Vec u.mem (sp+acc wide) addr (width wide*(i+1)) last (chunks wide xs (i+1)) := by
  have lo := e.space.low
  have hi := e.space.high
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (allocated e p o cost pc h4 g ix v) ?_
  rintro t tp ⟨t4,tg,f,td,⟨k,kl,ku,pt,vt⟩⟩
  have et := e.pass f
  have wi0 : width wide*i+width wide≤128 := by cases wide <;> simp [Stream.width] <;> omega
  have right := vt.right pt (by rw [Nat.mul_succ];have := width_ok wide;omega)
  rw [Nat.mul_succ] at right
  have left := (fixedLen e f).1.trans l
  refine chain (appendChunk wide t sp len i _ _ tp t4 tg left hi (et.space.wr (by omega) (by omega))
    vt.pointer (vt.len.trans (chunkLen ..)) ix (by omega) (pt.wr (by omega) (by omega))) ?_
  rintro u up ⟨u4,ug,mu⟩
  obtain ⟨fu,pu,vu⟩ := store_ok (origin:=origin) et.space pt vt td (by omega)
  rw [← mu] at fu pu vu
  have eu := et.pass fu
  refine (branch wide u sp _ _ _ _ up u4 ug ((fixedLen et fu).1.trans left) hi
    (eu.space.wr (by omega) (by omega)) wi ix).mono ?_
  rintro w ⟨w4,wg,wp,wr,mw⟩
  rw [mw]
  exact ⟨w4,wg,f.trans fu (fun _ _ q => ⟨q,q⟩),wr,_,_,by omega,by rw [Nat.mul_succ];omega,wp,pu,vu⟩


end Sha.Mgf
end HarnessX86.Process
