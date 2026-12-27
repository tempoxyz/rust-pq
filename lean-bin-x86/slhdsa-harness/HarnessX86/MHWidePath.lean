import HarnessX86.MHWideCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 1100000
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

theorem wide_path (w : Wide q) (e : Env q z s.mem) (p : Pool s.mem (z.start q))
    (pc : s.rip=BitVec.ofNat 64 q.long) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed q z true s) (b : Book q z s0 s.mem) (cut : q.cut≤z.len) :
    ReachesRet image (BitVec.ofNat 64 q.back) s fun u =>
      outerRegs q z u ∧ innerDone q z s u := by
  have l := w.real.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have sz := e.len
  have ar := e.rand.apart
  have ap := e.pub.apart
  have at0 := e.root.apart
  have am := e.msg.apart
  have hm := e.msg.hi
  have dim : q.frame=368 ∧ q.buf=48 ∧ q.dig=184 ∧ q.save=312 ∧ q.rootAt=32 ∧ q.wide=true ∧
      wback q<2^47 ∧ q.back<2^47 := by rcases w with rfl|rfl <;> decide
  obtain ⟨fr,buf,dig,local0,rt,large,ret0,ret1⟩ := dim
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  obtain ⟨pre,post⟩ := wideCode w
  refine chain (pre s z pc h4 r (by rw [← rt];exact b.root) (by omega) (by omega) e.space.align
    (e.wr (by omega) (by omega)) e.rand.hi e.rand.read (by omega)
    e.pub.hi e.pub.read (by omega) e.root.hi e.root.read (by omega) (by omega)
    (accessible_mono _ e.msg.read (by omega) (by omega)) (by omega)) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,t3,tg,mt⟩
  obtain ⟨f,val0⟩ := pack_ok w e cut
  let a := {s with mem:=pack q s.mem z}
  have ea : Env q z a.mem := e.next l (f.mono (by simp [inside];intros;omega))
  refine chain (Sha.call64 a t z.sp (z.sp+248) 0x200348 (z.sp+48) 0 128 _ tp t4 t7 t6 t2 t1 t8 mt
    (by omega) (by omega) ret0 (by omega) (by decide) (by omega) (by decide) (by omega)
    (by omega) (by omega) (ea.wr (by omega) (by omega)) (ea.wr (by omega) (by omega))
    (Seed.ivAccess ea.space.rom.rom) (accessible_read_of_write _ (ea.wr (by omega) (by omega)))
    ea.space.rom (Seed.ivBank ea.space.rom.rom) rfl) ?_
  rintro u up ⟨u4,gu,fu,bu⟩
  have f0 := f.trans fu (rs'':=[(z.sp-1400,z.sp),(z.sp+48,z.sp+312)]) (by simp;intros;omega)
  have f' := f0.mono (rs':=inside q z) (by simp [inside];intros;omega)
  have eu := e.next l f'
  have pu := p.pass f0 (by simp;omega) (by simp;omega)
  change Bank u.mem _ (Spec.SHA512.compress _ (outBytes (pack q s.mem z) (z.sp+48) 128)) at bu
  rw [val0] at bu
  refine chain (post u z up u4 (gu.r3.trans t3) (tg.pass gu) cut sz.2 (by omega)
    (by omega) (eu.wr (by omega) (by omega))) ?_
  rintro y yp ⟨y4,y7,y6,y2,y1,y8,my,yg⟩
  have win := continueSpace l eu pu cut
  rw [dig,large] at win
  refine (Stream.S64.call u y _ _ _ _ _ _ _ _ _ yp y4 y7 y6 y2 y1 y8 my ret1 win
    (accessible_read_of_write _ (eu.wr (by omega) (by omega))) (by omega) (by omega) bu
    (W64.compress_size _ _) (by omega) rfl).mono ?_
  rintro x ⟨x4,gx,fx,⟨o,ol,ou,px⟩,bx⟩
  have hlen : (z.front q).length=128 := by rw [front_size l e cut,Config.inputBlock,large];rfl
  rw [(eu.msg.slice cut).2,hashed64 hlen,exactSplit] at bx
  refine ⟨yg.pass gx,x4,f'.trans fx (by simp [inside,Stream.changeSet];intros;omega),
    ⟨o,ol,by omega,px⟩,?_⟩
  rw [Args.inner,dig,large]
  exact bx


end Sha.Message
end HarnessX86.Process
