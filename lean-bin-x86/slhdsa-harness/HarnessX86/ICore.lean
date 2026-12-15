import HarnessX86.ILead
import HarnessX86.ILink
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}
variable {z : Args}

theorem calculated (e : Room z s.mem) (pc : s.rip=0x20b0e0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z s)
    (b : Bank s.mem (z.ctx+64) v) (hv : v.length=8) :
    ReachesRet image 0x20b39b s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+128) ∧
      MemFrame s.mem t.mem [(z.sp,z.sp+352),(z.d,z.d+16)] ∧
      slots s t.mem (z.sp+304) pushes ∧
      outBytes t.mem z.d 16=(Portable.hash (compress v (pairBytes z s.mem))).take 16 := by
  have lo := e.lo
  have hi := e.hi
  have nc := e.nc
  have nd := e.nd
  refine chain (expand e pc h4 r) ?_
  rintro t tp ⟨t4,t6,g,bk⟩
  refine chain (link t z.sp z.ctx tp t4 t6 hi e.hc ((g.frame.accessible _ _ _).trans e.stack)
    ((g.frame.accessible _ _ _).trans e.ctx) (b.pass g.frame (by simp [hv];omega)) hv) ?_
  rintro u up ⟨u4,u11,ur,u9,mu⟩
  obtain ⟨f,c⟩ := stash_ok t.mem z.sp v
  rw [← mu] at f c
  have gu : Held z s u := g.pass (f.mono (by simp [workspace];intros;omega))
  have bu := bk.pass f (by simp)
  refine chain (round20b2e0.correct (p:=z.sp+48) (sp:=z.sp+128)
    (by simp [rd20b2e0,Nat.add_assoc]) (by omega) up u4 u11 ur
    ((gu.frame.accessible _ _ _).trans (accessible_read_of_write _
      (accessible_mono _ e.stack (by omega) (by omega))))
    (e.rom.rom.frame gu.frame (by simp;omega)) bu) ?_
  rintro a ap ⟨a4,_,k,ma,mir,regs⟩
  have ga : Held z s a := by
    refine ⟨?_,?_,?_⟩ <;> rw [ma]
    · exact gu.frame
    · exact gu.saved
    · exact gu.dst
  refine (finish a z.sp z.d v _ ap a4 ((k 9 (by decide)).trans u9)
    (by rw [ma];exact c) regs mir ga.dst hi e.hd
    ((ga.frame.accessible _ _ _).trans e.stack) ((ga.frame.accessible _ _ _).trans e.out)).mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt,W32.feed_spec]
  have out := Portable.emit_frame a.mem z.d (W32.feed v (W32.rounds (schedule (pairBytes z s.mem)) (W32.beginState v) 64)) 4
  refine ⟨t4,ga.frame.trans out (by simp <;> intros <;> omega),
    ga.saved.frame out (by simp [pushes];omega),Portable.emit_out _ _ _ 4 ?_⟩
  simp [W32.feed]

theorem leave (s t : State) (sp ret : Nat) (pc : t.rip=0x20b39b#64)
    (h4 : t.regs 4=BitVec.ofNat 64 (sp+128)) (hi : sp+360≤2^47)
    (hw : t.mem.accessible sp 360 true) (sl : slots s t.mem (sp+304) pushes)
    (hr : ret<2^47) (ra : t.mem.readLE (sp+352) 8=ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+360) ∧ saved s u ∧ u.mem=t.mem := by
  have h3 := sl 0 3 rfl
  have h12 := sl 1 12 rfl
  have h13 := sl 2 13 rfl
  have h14 := sl 3 14 rfl
  have h15 := sl 4 15 rfl
  have h5 := sl 5 5 rfl
  simp [Nat.add_assoc] at h3 h12 h13 h14 h15 h5
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega

end Sha.SmallPair
end HarnessX86.Process
