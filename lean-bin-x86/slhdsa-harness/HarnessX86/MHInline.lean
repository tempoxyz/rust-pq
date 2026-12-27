import HarnessX86.MHWords
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 1150000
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

def ivArea (sp : Nat) := [(sp+64,sp+72),(sp+112,sp+368)]

theorem read16 (e : Env c16 z s.mem) (pc : s.rip=0x20826f#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed c16 z true s) (b : Book c16 z s0 s.mem) (cut : 16≤z.len) :
    ReachesRet image 0x2083c0 s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ u.regs 0=16#64 ∧ stable rd208440.live s u ∧
      MemFrame s.mem u.mem (ivArea z.sp) ∧ u.mem.readLE (z.sp+64) 8=z.buf c16 ∧
      Bank u.mem (z.sp+112) (Spec.SHA256.blockWords (z.front c16)) := by
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have hm := e.msg.hi
  have am := e.msg.apart
  have ap := e.pub.apart
  have ar := e.root.apart
  have l : Layout c16 := Real.layout (Or.inl rfl)
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  simp only [c16] at hi ap ar am
  refine chain (zero16 s z pc h4 (r.2 rfl) e.space.align (by omega) (e.wr (by omega) (by simp [c16]))) ?_
  rintro t tp ⟨tg,t0,mt⟩
  have size : z.buf c16<2^47 := by simp [Args.buf,c16];omega
  obtain ⟨f,sb⟩ := init16_ok s z size
  rw [← mt] at f sb
  have et := e.pass l (f.mono (by simp [changes,c16,zeroArea];intros;omega))
  have rt : first c16 z t := by unfold first;rw [tg];exact r.1
  refine (words16 t z tp (by rw [tg,h4]) rt e.space.align (by omega) (et.wr (by omega) (by simp [c16])) t0
    ((f.readLE _ _ (by simp [zeroArea])).trans b.root) et.rand.hi et.rand.read et.pub.hi et.pub.read
    (by omega) et.root.hi et.root.read (by omega) (by omega) (accessible_mono _ et.msg.read (by omega)
      (by omega)) (by omega)).mono ?_
  rintro u ⟨u4,u0,gu,mu⟩
  obtain ⟨fu,bv⟩ := front16_ok et cut
  rw [← mu] at fu bv
  exact ⟨u4,u0,fun j hj => (gu j hj).trans (by rw [tg]),f.trans fu
    (by simp [ivArea,zeroArea];intros;omega),(fu.readLE _ _ (by simp)).trans sb,bv⟩

theorem block16 (e : Env c16 z s.mem) (pc : s.rip=0x20826f#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed c16 z true s) (b : Book c16 z s0 s.mem) (cut : 16≤z.len) :
    ReachesRet image 0x2084d9 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ stable rd208440.live s t ∧
      MemFrame s.mem t.mem (ivArea z.sp) ∧ t.mem.readLE (z.sp+64) 8=z.buf c16 ∧
      mirrors rd208440 t ∧ W32.inRegs rd208440 t (W32.rounds (Spec.SHA256.schedule (z.front c16))
        (W32.beginState Spec.SHA256.H0) 64) := by
  have lo := e.space.low
  have hi := e.top
  have bot : 0x227db0≤bssEnd := by decide
  simp only [c16] at hi
  refine chain (read16 e pc h4 r b cut) ?_
  rintro t tp ⟨t4,t0,gt,f,sb,bt⟩
  refine (runFirst t z.sp tp t4 t0 (by omega) (by omega)
    ((f.accessible _ _ _).trans (e.wr (by omega) (by simp [c16])) )
    (e.space.rom.rom.frame f (by simp [ivArea];omega)) bt).mono ?_
  rintro u ⟨u4,gu,fu,bu⟩
  exact ⟨u4,gt.trans gu,f.trans fu (by simp [ivArea];intros;omega),
    (fu.readLE _ _ (by simp)).trans sb,bu⟩


end Sha.Message
end HarnessX86.Process
