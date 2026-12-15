import HarnessX86.QStart
import HarnessX86.QConst
import HarnessX86.QEnds
import HarnessX86.QMark16
import HarnessX86.QMark24
import HarnessX86.QMark32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

theorem handlers (h : Known q) : ToPRF q ∧ LoadType q ∧ Mark q ∧ Send q ∧ Exit q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨toPRF16,load16,mark16,send16,exit16⟩
  · exact ⟨toPRF24,load24,mark24,send24,exit24⟩
  · exact ⟨toPRF32,load32,mark32,send32,exit32⟩

def secret (p : Spec.Params) (ad : Spec.Adrs) (pk sk : Bytes) (j : Nat) :=
  Spec.PRF p pk sk (prfAddr ad j)

theorem secret_len (h : Shape q) (hp : Params p q) (lp : pk.length=q.n) (ls : sk.length=q.n)
    (ad : Spec.Adrs) (j : Nat) : (secret p ad pk sk j).length=q.n :=
  Digest.prf_len hp.family hp.n h.small lp ls _

def content (p : Spec.Params) (q : Variant) (ad : Spec.Adrs) (pk sk : Bytes) (j : Nat) :=
  Digest.cell (wotsAddr ad j) q.n (secret p ad pk sk j)

def batchFrame (z : Args) := [(z.sp-728,z.sp+4328)]

theorem derive (h : Known q) (hp : Params p q) (e : SkRoom q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4328))
    (r : argRegs z s) (cache : Seed.Cached s.mem z.ctx q.n pk) :
    ReachesRet image (BitVec.ofNat 64 q.ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ Placed z s t ∧ MemFrame s.mem t.mem (batchFrame z) ∧
      slots s t.mem (z.sp+4304) pushSet ∧
      ∀j,j<q.l → outBytes t.mem (atCell z j) 64=
        Digest.cell (prfAddr (adrs s.mem z.addr) j) q.n
          (secret p (adrs s.mem z.addr) pk (outBytes s.mem z.sk q.n) j) := by
  have lo := e.lo
  have hi := e.hi
  have ct := e.ctx
  have cap := h.shape.cap
  refine chain (prepareBlocks h e pc h4 r) ?_
  rintro t tp ⟨g,f,sl,all⟩
  have et := e.pass f (by simp;omega)
  refine chain ((handlers h).1 s t z tp g (by omega) (by omega) (et.wr (by omega) (by omega))) ?_
  rintro u up ⟨u4,u7,u6,u2,u1,u8,u9,mu,ru⟩
  refine (runConst h.shape t u z.sp (z.sp+16) z.ctx 0x2005a0 1 q.ret up u4 u7 u6 u2 u1 u8 u9 mu
    lo (by omega) e.align h.shape.ret (by omega) (by omega) e.ctxHi (by omega)
    (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega)) et.ctxR et.rom
    (cache.pass f (by simp;omega)) (const1 et.rom.rom) (by decide) (by decide)).mono ?_
  rintro w ⟨w4,c,fw,out⟩
  refine ⟨w4,ru.keep c,f.trans fw (by simp [batchFrame];intros;omega),
    sl.frame fw (by simp [pushSet];omega),?_⟩
  intro j hj
  unfold atCell at *
  rw [out j hj,all j hj,Digest.single_prf hp.family hp.n h.shape.small cache.len (out_len _ _ _)
    (prfAddr _ _) 0]
  rfl

theorem withType (h : Known q) (hp : Params p q) (e : SkRoom q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4328))
    (r : argRegs z s) (cache : Seed.Cached s.mem z.ctx q.n pk) :
    ReachesRet image (BitVec.ofNat 64 q.sent) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ Placed z s t ∧ MemFrame s.mem t.mem (batchFrame z) ∧
      slots s t.mem (z.sp+4304) pushSet ∧
      ∀j,j<q.l → outBytes t.mem (atCell z j) 64=
        content p q (adrs s.mem z.addr) pk (outBytes s.mem z.sk q.n) j := by
  have lo := e.lo
  have hi := e.hi
  have ne := e.addr
  have cap := h.shape.cap
  refine chain (derive h hp e pc h4 r cache) ?_
  rintro t tp ⟨t4,g,f,sl,all⟩
  have et := e.pass f (by simp [batchFrame];omega)
  refine chain ((handlers h).2.1 t z.addr tp g.2.1 e.addrHi et.addrR) ?_
  rintro u up ⟨u4,mu,cu,tag⟩
  refine ((handlers h).2.2.1 u z.sp up (u4.trans t4) (by omega)
    (by rw [mu];exact et.wr (by omega) (by omega))).mono ?_
  rintro w ⟨regs,mw⟩
  have pw := paint_frame u.mem z.sp (u.regs 0 |>.setWidth 8 |>.toNat) q.l
  rw [← mw,mu] at pw
  have placed := g.keep cu
  refine ⟨by rw [regs,u4,t4],?_,f.trans pw (by simp [batchFrame];intros;omega),
    sl.frame pw (by simp [pushSet];omega),?_⟩
  · unfold Placed Common at *
    rw [regs];exact placed
  intro j hj
  unfold atCell at *
  rw [mw,paint_out _ _ _ _ j hj,mu,all j hj,tag,f.readLE _ _ (by simp [batchFrame];omega),single_byte]
  rw [retag]
  rfl

end Sha.Keys
end HarnessX86.Process
