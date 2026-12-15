import HarnessX86.MHTriple
import HarnessX86.MHCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 980000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

variable {s0 : State}

def innerDone (q : Config) (z : Args) (s t : State) :=
  t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (inside q z) ∧
    (∃ off, z.start q≤off ∧ off≤z.start q+1520 ∧ Pool t.mem off) ∧
    outBytes t.mem (z.sp+q.dig) (width q.wide)=z.inner q

theorem small_path (h : Real q) (e : Env q z s.mem) (p : Pool s.mem (z.start q))
    (pc : s.rip=BitVec.ofNat 64 q.short) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed q z true s) (b : Book q z s0 s.mem) (less : z.len<q.cut) :
    ReachesRet image (BitVec.ofNat 64 q.raw) s fun u =>
      carried q z u ∧ innerDone q z s u := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have mx := l.high
  have fr := l.frame
  have dims := l.dig
  have max0 := l.pad
  have top : z.start q+1520≤limit := by unfold Args.start;omega
  have ap := e.msg.apart
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  have rt : q.cpRet<2^47 ∧ q.raw<2^47 := by rcases h with rfl|rfl|rfl <;> decide
  obtain ⟨cp,iv⟩ := shortCode h
  refine chain (gather h e p pc h4 r b less) ?_
  rintro t tp ⟨t4,tg,f,⟨ptr,off,tl,ol,ou,pl,pu,pt,bt⟩⟩
  have et := e.next l f
  refine chain (cp t z ptr tp t4 tg tl (by omega) (by omega) (et.wr (by omega) (by omega)) pt.got) ?_
  rintro u up ⟨ug,ur,mu⟩
  refine chain (Scratch.copyToHeap et.space pt ur up mu rt.1 (by omega) pu e.msg.hi
    (by unfold Args.start at pl;omega) et.msg.read) ?_
  rintro w wp ⟨w4,gw,fw,pw,x⟩
  have fk := f.trans fw (rs'':=inside q z) (by simp [inside];intros;omega)
  have ew := e.next l fk
  have val0 : outBytes w.mem ptr (3*q.n+z.len)=z.src := by
    rw [out_join,x,et.msg.val,bytes_frame fw _ _ (by simp;omega),bt]
    rfl
  refine chain (iv w z ptr wp w4 (ug.pass gw) (by omega) (by omega) (ew.wr (by omega) (by omega))) ?_
  rintro y yp ⟨yg,yc⟩
  have window : Stream.Window z.sp off (z.sp+q.dig) ptr (3*q.n+z.len) (width q.wide) w.mem :=
    ⟨lo,by omega,ew.space.align,ew.wr (by omega) (by omega),ew.wr (by omega) (by omega),by omega,by omega,
      pw.rd (by omega) (by omega),by omega,by omega,by omega,by omega,pw,ew.space.rom⟩
  refine (Stream.call q.wide w y _ _ _ _ _ _ yc rt.2 window (by omega)).mono ?_
  rintro a ⟨a4,ga,fa,⟨o,ol',ou',pa⟩,bv⟩
  rw [val0] at bv
  exact ⟨yg.pass ga,a4,fk.trans fa (by simp [inside,Stream.changeSet];intros;omega),
    ⟨o,by omega,by omega,pa⟩,bv⟩


end Sha.Message
end HarnessX86.Process
