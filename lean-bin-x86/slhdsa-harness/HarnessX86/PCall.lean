import HarnessX86.PChain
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

/-- SysV call rule. The seventh argument is passed on the caller's stack;
    the two count arrays need not be disjoint from one another. -/
theorem call (h : Real c) (s t : State) (sp blocks len first last p n1 n2 ret : Nat)
    (pc : t.rip=BitVec.ofNat 64 c.entry) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 p) (h6 : t.regs 6=BitVec.ofNat 64 blocks)
    (h2 : t.regs 2=BitVec.ofNat 64 len) (h1 : t.regs 1=BitVec.ofNat 64 first)
    (h8 : t.regs 8=BitVec.ofNat 64 n1) (h9 : t.regs 9=BitVec.ofNat 64 last)
    (m : t.mem=s.mem.writeLE (sp-8) 8 ret) (arg : s.mem.readLE sp 8=n2)
    (l1 : len≤n1) (l2 : len≤n2) (hn1 : n1<2^64) (hn2 : n2<2^64) (pos : 0<len)
    (cnt : len≤128) (lo : 0x227db0≤sp-(c.frame+8)) (hs : sp+8≤2^47) (al : sp%16=0)
    (hrt : ret<2^47) (hd : blocks+64*len≤2^47) (hd0 : 0x227db0≤blocks)
    (hi : first+4*len≤2^47) (hj : last+4*len≤2^47) (hp : p+32≤2^47)
    (nd : sp≤blocks ∨ blocks+64*len≤sp-(c.frame+8))
    (ni : sp≤first ∨ first+4*len≤sp-(c.frame+8))
    (nj : sp≤last ∨ last+4*len≤sp-(c.frame+8))
    (np : sp≤p ∨ p+32≤sp-(c.frame+8))
    (di : blocks+64*len≤first ∨ first+4*len≤blocks)
    (dj : blocks+64*len≤last ∨ last+4*len≤blocks)
    (hw : s.mem.accessible (sp-(c.frame+8)) (c.frame+16) true)
    (wd : s.mem.accessible blocks (64*len) true)
    (ri : s.mem.accessible first (4*len) false)
    (rj : s.mem.accessible last (4*len) false) (rp : s.mem.accessible p 32 false)
    (rom : Constants s.mem) (bank : Bank s.mem p v) (hv : v.length=8) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-(c.frame+8),sp),(blocks,blocks+64*len)] ∧
      ∀j,j<len → outBytes u.mem (blocks+64*j) 64=transform v c.n
        (outBytes s.mem (blocks+64*j) 64) (s.mem.readLE (first+4*j) 4) (s.mem.readLE (last+4*j) 4) := by
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [m]
    exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp <;> intros <;> omega)
  have ff : c.frame=c.acc+56 := rfl
  have align : c.frame%16=0 := by rcases h with rfl|rfl|rfl <;> decide +kernel
  let z : Batch := ⟨sp-c.frame,blocks,len,first,last⟩
  have eq : z.sp+c.frame=sp := Nat.sub_add_cancel (by omega)
  have eq4 : z.sp+c.acc+48=sp-8 := by omega
  have et : Valid z c t.mem := by
    refine ⟨⟨?_,?_,?_,(f.accessible _ _ _).trans (accessible_mono _ hw ?_ ?_),
      rom.pass f (by simp;omega)⟩,cnt,hd,hd0,hi,hj,?_,?_,?_,di,dj,(f.accessible _ _ _).trans wd,
      (f.accessible _ _ _).trans ri,(f.accessible _ _ _).trans rj⟩ <;> simp only [z] <;> omega
  have rt : t.mem.readLE (z.sp+c.acc+48) 8=ret := by
    rw [eq4,m,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  have lastArg : t.mem.readLE (z.sp+c.frame) 8=n2 := by
    rw [eq,f.readLE _ _ (by simp),arg]
  have exec := correct h et p n1 n2 ret pc (by rw [eq4,h4]) h7 h6 h2 h1 h8 h9 lastArg
    l1 l2 hn1 hn2 pos (by omega) hp (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((f.accessible _ _ _).trans rp) (bank.pass f (by simp [hv];omega)) hv hrt rt
  refine exec.mono ?_
  rintro u ⟨u4,cr,fu,out⟩
  rw [eq] at u4
  refine ⟨u4,cr,f.trans fu (by simp [z];intros;omega),?_⟩
  intro j hj
  have val := out j hj
  simp only [computed,Batch.atBlock,z] at val
  rw [val,bytes_frame f _ _ (by simp;omega),f.readLE _ _ (by simp;omega),f.readLE _ _ (by simp;omega)]

end Sha.Portable
end HarnessX86.Process
