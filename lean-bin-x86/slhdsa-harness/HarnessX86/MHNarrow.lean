import HarnessX86.MHInline
import HarnessX86.MHFeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 900000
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

def iv16Area (z : Args) := [(z.sp+32,z.sp+72),(z.sp+112,z.sp+368)]

theorem computed16 (e : Env c16 z s.mem) (pc : s.rip=0x20826f#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed c16 z true s) (b : Book c16 z s0 s.mem) (cut : 16≤z.len) :
    ReachesRet image 0x20852e s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ u.regs 5=BitVec.ofNat 64 z.pm ∧
      u.regs 13=BitVec.ofNat 64 z.len ∧ u.regs 15=32#64 ∧ MemFrame s.mem u.mem (iv16Area z) ∧
      u.mem.readLE (z.sp+64) 8=z.buf c16 ∧
      Bank u.mem (z.sp+32) (Spec.SHA256.compress Spec.SHA256.H0 (z.front c16)) := by
  have hi := e.top
  simp only [c16] at hi
  refine chain (block16 e pc h4 r b cut) ?_
  rintro t tp ⟨t4,g,f,sb,mr,tv⟩
  refine (feed t z.sp _ tp t4 (by omega)
    ((f.accessible _ _ _).trans (e.wr (by omega) (by simp [c16]))) mr tv).mono ?_
  rintro u ⟨u4,gu,mu⟩
  have k := g.trans gu
  rw [← W32.feed_spec] at mu
  have fu := W32.writeState_frame t.mem (z.sp+32) (Spec.SHA256.compress Spec.SHA256.H0 (z.front c16))
  have bu := W32.state_ok t.mem (z.sp+32) _ (W32.compress_size Spec.SHA256.H0 (z.front c16))
  rw [← mu] at fu bu
  exact ⟨u4,(k 5 (by decide)).trans r.1.2.2.1,(k 13 (by decide)).trans r.1.2.2.2,
    (k 15 (by decide)).trans (r.2 rfl).2,f.trans fu (by simp [ivArea,iv16Area];intros;omega),
    (fu.readLE _ _ (by simp)).trans sb,bu⟩

def narrow (z : Args) :=
  [(z.sp-1816,z.sp),(z.sp+32,z.sp+72),(z.sp+112,z.sp+408),(Arena.base+z.start c16,cursor+8)]

theorem narrow_path (e : Env c16 z s.mem) (p : Pool s.mem (z.start c16))
    (pc : s.rip=0x20826f#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed c16 z true s) (b : Book c16 z s0 s.mem) (cut : 16≤z.len) :
    ReachesRet image 0x208553 s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ u.regs 15=32#64 ∧ u.mem.readLE (z.sp+64) 8=z.buf c16 ∧
      MemFrame s.mem u.mem (narrow z) ∧
      (∃ off,z.start c16≤off ∧ off≤z.start c16+1520 ∧ Pool u.mem off) ∧
      outBytes u.mem (z.sp+376) 32=z.inner c16 := by
  have hi := e.top
  have lo := e.space.low
  have size := e.len
  have l : Layout c16 := Real.layout (Or.inl rfl)
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  simp only [c16] at hi
  refine chain (computed16 e pc h4 r b cut) ?_
  rintro t tp ⟨t4,t5,t13,t15,f,sb,bt⟩
  have et := e.pass l (f.mono (by simp [iv16Area,changes,c16];intros;omega))
  have pt := p.pass f (by simp [iv16Area];omega) (by simp [iv16Area];omega)
  refine chain (launch16 t z tp t4 t5 t13 t15 cut (by omega) (by omega) (et.wr (by omega) (by omega))) ?_
  rintro u up ⟨u4,u7,u6,u2,u1,u8,mu,u15⟩
  refine (Stream.S32.call t u z.sp (z.start c16) (z.sp+376) (z.sp+32) (z.pm+16) (z.len-16) 64
    0x208553 _ up u4 u7 u6 u2 u1 u8 mu (by decide) (continueSpace l et pt cut)
    (accessible_read_of_write _ (et.wr (by omega) (by simp [c16]))) (by omega) (by omega) bt
    (W32.compress_size _ _) (by omega) rfl).mono ?_
  rintro a ⟨a4,ga,fa,⟨o,ol,ou,pa⟩,ba⟩
  have hlen : (z.front c16).length=64 := front_size l et cut
  have eq : outBytes t.mem (z.pm+16) (z.len-16)=z.suffix c16 := (et.msg.slice cut).2
  rw [eq,hashed32 hlen,exactSplit] at ba
  exact ⟨a4,ga.r15.trans u15,(fa.readLE _ _ (by simp [Stream.changeSet];omega)).trans sb,
    f.trans fa (by simp [narrow,iv16Area,Stream.changeSet];intros;omega),⟨o,ol,by omega,pa⟩,ba⟩


end Sha.Message
end HarnessX86.Process
