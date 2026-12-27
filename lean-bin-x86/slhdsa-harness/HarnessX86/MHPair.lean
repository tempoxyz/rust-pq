import HarnessX86.MHAppend
import HarnessX86.MHSeed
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

theorem pair (h : Real q) (e : Env q z m) (p : Pool m off)
    (o : z.origin≤off) (room : off+3*q.n≤limit)
    (pc : s.rip=0x208a00#64) (r : armed q z inner s)
    (g : Scratch.request s z.sp (q.hdr z.sp inner) 0 q.n)
    (ms : s.mem=(Scratch.vacant m (q.hdr z.sp inner)).writeLE (z.sp-8) 8 (q.reqPC inner)) :
    ReachesRet image (BitVec.ofNat 64 (if inner then 0x208a00 else q.choose)) s fun u =>
      control q z inner u (Arena.base+(off+q.n)) ∧
      ∃ a, u.mem=(if inner then a.writeLE (z.sp-8) 8 q.third else a) ∧
        MemFrame m a (pairArea z.sp (q.hdr z.sp inner) off) ∧ Pool a (off+3*q.n) ∧
        Vec a (q.hdr z.sp inner) (Arena.base+(off+q.n)) (2*q.n) (off+3*q.n) z.part := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have ap := e.pub.apart
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  obtain ⟨lb,ub⟩ := pair_hd l z inner
  refine chain (beginPair h e p o room pc r g ms) ?_
  rintro t tp ⟨t4,tg,f,pt,vt⟩
  have et := pair_pass e l o f
  refine (need h inner t z _ tp t4 tg vt.head vt.pointer (vt.len.trans e.rand.length)
    (by omega) (by omega) (et.wr (by omega) (by omega)) et.pub.hi et.pub.read (by omega)
    (pt.wr (by omega) (by omega)) (by omega)).mono ?_
  rintro u ⟨ug,mu⟩
  obtain ⟨fu,pu,vu⟩ := insert_ok h et pt vt e.rand.length et.pub (by omega) lb ub
  exact ⟨ug,_,mu,f.trans fu (by simp [pairArea];intros;omega),pu,vu⟩

structure Pair (q : Config) (z : Args) (m : Memory) : Prop where
  cap : m.readLE z.sp 8=2*q.n
  ptr : m.readLE (z.sp+8) 8=z.buf q
  len : m.readLE (z.sp+16) 8=2*q.n
  data : outBytes m (z.buf q) (2*q.n)=z.part

theorem Pair.pass (e : Env q z m) (l : Layout q) (p : Pair q z m)
    (f : MemFrame m m1 (inside q z)) : Pair q z m1 := by
  have lo := e.space.low
  have rb := e.room
  have fm := l.low
  have hi := l.high
  obtain ⟨_,ce,_,edge⟩ := Buffer.floor
  refine ⟨(f.readLE _ _ ?_).trans p.cap,(f.readLE _ _ ?_).trans p.ptr,(f.readLE _ _ ?_).trans p.len,
    (bytes_frame f _ _ ?_).trans p.data⟩ <;> simp [inside,Args.buf,Args.start] <;> omega

theorem outer (h : Real q) (e : Env q z s.mem) (p : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(q.frame-8)))
    (rg : initialRegs z s) (len0 : s.mem.readLE (z.sp+q.frame) 8=z.len) :
    ReachesRet image (BitVec.ofNat 64 q.choose) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ armed q z true t ∧
      MemFrame s.mem t.mem (changes q z) ∧ Pool t.mem (z.start q) ∧ Book q z s t.mem ∧ Pair q z t.mem := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have rb := e.room
  have mn := l.high
  have fr := l.frame
  have fm := l.low
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (entry h s z pc h4 rg len0 hi (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨tg,tr,mt⟩
  obtain ⟨ft,bk⟩ := startFacts h e
  have et := e.pass l (ft.mono (by simp [changes];intros;omega))
  have pt := p.pass ft (by simp;omega) (by simp;omega)
  refine (pair (inner:=false) h et pt (Nat.le_refl _) (by omega) tp tg tr mt).mono ?_
  rintro u ⟨⟨u4,rg',u12,u15⟩,a,mu,f,pu,vu⟩
  change u.mem=a at mu
  subst a
  have ff : MemFrame (startMem q z s) u.mem (localArea q z) :=
    f.mono (by simp [pairArea,Config.hdr,localArea];intros;omega)
  exact ⟨u4,⟨rg',fun _ => ⟨u12,u15⟩⟩,ft.trans f (by simp [pairArea,Config.hdr,changes];intros;omega),pu,
    bk.pass l et ff,⟨vu.head,vu.pointer,vu.len.trans e.size.2.1,by have := vu.value;rw [e.size.2.1] at this;exact this⟩⟩


end Sha.Message
end HarnessX86.Process
