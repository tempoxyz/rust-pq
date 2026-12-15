import HarnessX86.PBook
import HarnessX86.PLeave
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

/-- All blocks of a nonempty batch, including empty individual chains. -/
theorem correct (h : Real c) (e : Valid z c s.mem) (p n1 n2 ret : Nat)
    (pc : s.rip=BitVec.ofNat 64 c.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+c.acc+48))
    (h7 : s.regs 7=BitVec.ofNat 64 p) (h6 : s.regs 6=BitVec.ofNat 64 z.blocks)
    (h2 : s.regs 2=BitVec.ofNat 64 z.total) (h1 : s.regs 1=BitVec.ofNat 64 z.first)
    (h8 : s.regs 8=BitVec.ofNat 64 n1) (h9 : s.regs 9=BitVec.ofNat 64 z.last)
    (last : s.mem.readLE (z.sp+c.frame) 8=n2) (l1 : z.total≤n1) (l2 : z.total≤n2)
    (hn1 : n1<2^64) (hn2 : n2<2^64) (pos : 0<z.total) (hs : z.sp+c.frame+8≤2^47)
    (hp : p+32≤2^47) (ne : z.sp+c.frame≤p ∨ p+32≤z.sp-8)
    (hw : s.mem.accessible z.sp (c.frame+8) true) (hr : s.mem.accessible p 32 false)
    (bank : Bank s.mem p v) (hv : v.length=8)
    (hrt : ret<2^47) (ret0 : s.mem.readLE (z.sp+c.acc+48) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+c.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem [(z.sp-8,z.sp+c.acc+48),(z.blocks,z.blocks+64*z.total)] ∧
      ∀j,j<z.total → outBytes t.mem (z.atBlock j) 64=computed c z s.mem v j := by
  have lo := e.lo
  have ht := e.top
  have hf := e.firstHi
  have hl := e.lastHi
  have st := e.stack
  have a := e.firstSp
  have b := e.lastSp
  refine chain (enter h s z p n1 n2 v pc h4 h7 h6 h2 h1 h8 h9 last l1 l2 hn1 hn2 pos e.countLt
    (by omega) (by omega) (by omega) hs hp ne hw hr bank hv) ?_
  rintro t tp ⟨ot,w,mt⟩
  obtain ⟨f,sl,g⟩ := initial h e mt
  refine chain (loop h z.total pos (Nat.zero_add _) (e.pass f (by simp;omega)) tp ot g w) ?_
  rintro u up ⟨u4,gu,out⟩
  have fu : MemFrame s.mem u.mem [(z.sp-8,z.sp+c.acc+48),(z.blocks,z.blocks+64*z.total)] :=
    f.trans gu (by simp [Code.span,Batch.atBlock];intros;omega)
  have cap : z.sp+c.frame≤2^47 := by omega
  unfold Code.frame at st a b hw
  refine (leave h s u z.sp ret up u4 cap hrt
    ((fu.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    (sl.frame gu (by simp [pushes,Code.span,Batch.atBlock];omega))
    ((fu.readLE _ _ (by simp;omega)).trans ret0)).mono ?_
  rintro r ⟨r4,cr,mr⟩
  rw [mr]
  refine ⟨r4,cr,fu,?_⟩
  intro j hj
  rw [out j (Nat.zero_le _) hj]
  unfold computed
  unfold Batch.atBlock
  rw [bytes_frame f _ _ (by simp;omega),f.readLE _ _ (by simp;omega),f.readLE _ _ (by simp;omega)]

end Sha.Portable
end HarnessX86.Process
