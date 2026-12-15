import HarnessX86.YXmss
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

/-- Caller-facing rule. At most ten nested frames and one WOTS+ batch
are live at once; the bound is independent of the number of nodes. -/
structure Stack (c : Code) (z : Args) (m : Memory) : Prop where
  lo : 0x227db0+12160≤z.sp
  al : z.sp%16=0
  dest : z.sp≤z.d
  hi : z.d+c.size≤2^47
  pkLo : z.sp≤z.seed
  pkHi : z.seed+(96+c.size)≤2^47
  skAway : z.sk+c.size≤z.sp-12160 ∨ z.sp≤z.sk
  skHi : z.sk+c.size≤2^47
  layer : z.layer<2^32
  tree : z.tree<2^64
  stack : m.accessible (z.sp-12160) 12164 true
  write : m.accessible z.d c.size true
  pkRead : m.accessible z.seed (96+c.size) false
  skRead : m.accessible z.sk c.size false
  const : Constants m

theorem call (g : known c) (hp : Keys.Params p c.w.q) (s t : State) (z : Args)
    (e : Stack c z s.mem) (b : Seed.Cached s.mem z.seed c.size pk)
    (pc : t.rip=BitVec.ofNat 64 c.entry) (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (r : Regs z t i h) (f : fits i h) (hh : h≤9) (arg : s.mem.readLE z.sp 4=z.layer)
    (hr : ret<2^47) (mt : t.mem=s.mem.writeLE (z.sp-8) 8 ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(z.sp-12160,z.sp),(z.d,z.d+c.size)] ∧
      outBytes u.mem z.d c.size=outcome p c z s.mem pk i h := by
  have lo := e.lo
  have pk := e.pkLo
  have sk := e.skAway
  have al := e.al
  have cap := (layout g).frame
  have alg := (layout g).align
  have depth : c.frame+room h≤12160 := by unfold room;omega
  let y := {z with sp:=z.sp-c.frame}
  have eq : y.sp+c.frame=z.sp := by simp [y];omega
  have k : MemFrame s.mem t.mem [(z.sp-8,z.sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have et : Env c y h t.mem := by
    refine ⟨?_,?_,by rw [eq];exact e.dest,e.hi,by rw [eq];exact e.pkLo,e.pkHi,?_,e.skHi,e.layer,e.tree,
      (k.accessible _ _ _).trans (accessible_mono _ e.stack ?_ ?_),
      (k.accessible _ _ _).trans e.write,(k.accessible _ _ _).trans e.pkRead,
      (k.accessible _ _ _).trans e.skRead,e.const.pass k (by simp;omega)⟩ <;> simp only [y] <;> omega
  have ry : Regs y t i h := ⟨r.r7,r.r6,r.r2,r.r1,r.r8,r.r9⟩
  refine (xmss_node_with g hp h t y i ret _ et (b.pass k (by simp;omega)) pc (by rw [eq];exact h4)
    ry f (by omega) (by rw [eq,k.readLE _ _ (by simp),arg])
    (by rw [eq,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) hr).mono ?_
  rintro u ⟨u4,gu,fu,out⟩
  simp only [y,outcome,X.Args.addr] at out ⊢
  rw [bytes_frame k _ _ (by simp;omega)] at out
  exact ⟨by rw [u4,eq],gu,k.trans fu (by simp [fullFrame,y];intros;omega),out⟩

end Sha.Tree
end HarnessX86.Process
