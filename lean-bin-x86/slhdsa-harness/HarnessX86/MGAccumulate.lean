import HarnessX86.MGHash
import HarnessX86.MGResize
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

theorem fixedLen (e : Inputs wide sp seed len origin m xs) (f : MemFrame m m1 (bodyArea wide sp origin)) :
    m1.readLE (sp+24) 8=m.readLE (sp+24) 8 ∧
    m1.readLE (sp+destSlot wide) 8=m.readLE (sp+destSlot wide) 8 := by
  have lo := e.space.low
  have ce := Buffer.floor.2.1
  constructor <;> apply f.readLE <;> cases wide <;> simp [bodyArea,partialArea,digest,acc,scratch,top,destSlot] <;> omega

theorem longer (v : Vec m d ptr cap off xs) (h : off≤last) :
    Vec m d ptr cap last xs :=
  ⟨v.head,v.pointer,v.len,v.value,v.fits,v.addr,fun p => by have := v.prior p;omega⟩

theorem allocated (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem off)
    (o : origin≤off) (cost : off+1552≤limit)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (ix : i≤1)
    (v : Vec s.mem (sp+acc wide) ptr (width wide*i) off (chunks wide xs i)) :
    ReachesRet image (BitVec.ofNat 64 (spaceAt wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ track wide u len i ∧ MemFrame s.mem u.mem (bodyArea wide sp origin) ∧
      outBytes u.mem (sp+digest wide) (width wide)=roundBytes wide xs i ∧
      ∃ k,off≤k ∧ k≤off+1424 ∧ Pool u.mem (k+width wide*(i+1)) ∧
        Vec u.mem (sp+acc wide) (Arena.base+k) (width wide*(i+1)) (k+width wide*(i+1)) (chunks wide xs i) := by
  have lo := e.space.low
  have hi := e.space.high
  have dim0 := dim wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (hashOne e p o (by omega) pc h4 g ix) ?_
  rintro t tp ⟨t4,tg,f,⟨k,kl,ku,pt⟩,ht⟩
  have et := partial_pass e f o
  have vt : Vec t.mem (sp+acc wide) ptr (width wide*i) k (chunks wide xs i) := by
    have hdr : Outside (sp+acc wide) 24 (partialArea wide sp off) := by
      cases wide <;> simp [partialArea,acc,digest,scratch,top] <;> omega
    by_cases hz : i=0
    · subst i
      exact ⟨(f.readLE _ _ (hdr.of_sub (by omega) (by omega))).trans v.head,
        (f.readLE _ _ (hdr.of_sub (by omega) (by omega))).trans v.pointer,
        (f.readLE _ _ (hdr.of_sub (by omega) (by omega))).trans v.len,
        rfl,v.fits,v.addr,(longer v kl).prior⟩
    · have : 0<width wide*i := Nat.mul_pos (by have := width_ok wide;omega) (by omega)
      have := v.right p this
      exact longer (v.frame f hdr (by rw [chunkLen];simp [partialArea];omega)) kl
  refine chain (resize wide t sp len i tp t4 tg (by omega) hi (et.space.wr (by omega) (by omega)) vt.head) ?_
  rintro u up ⟨ug,req,mu⟩
  have nc : Method.reserve8.alloc (width wide*i) (width wide*i+width wide)=width wide*(i+1) ∧
      width wide*(i+1)≤128 := by cases wide <;> simp [Method.alloc,Method.minCap,Stream.width] <;> omega
  refine (Scratch.reserve et.space pt vt req up mu (by cases wide <;> decide) (by omega) (by omega)
    nc.1 (by omega)).mono ?_
  rintro w ⟨w4,gw,fw,pw,vw⟩
  refine ⟨w4,ug.pass gw,f.trans fw (by simp [bodyArea,partialArea,Scratch.touched];intros;omega),
    (bytes_frame fw _ _ ?_).trans ht, k,kl,ku,pw,vw⟩
  cases wide <;> simp [Scratch.touched,acc,digest,Stream.width] <;> omega


end Sha.Mgf
end HarnessX86.Process
