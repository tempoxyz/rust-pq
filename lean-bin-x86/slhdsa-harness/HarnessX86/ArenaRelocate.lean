import HarnessX86.ArenaSpace
import HarnessX86.ArenaReturn
import HarnessX86.ArenaPick
import HarnessX86.ArenaMove
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

structure Code (k : Kind) : Prop where
  entry : Head k
  initial : Initial k
  move : Move k
  back : Back k
  emit : Emit k
  restore : Restore k

theorem fast : Code .fast := ⟨fastHead,firstFast,moveFast,backFast,emitFast,restoreFast⟩
theorem byte : Code .byte := ⟨byteHead,firstByte,moveByte,backByte,emitByte,restoreByte⟩
theorem word : Code .word := ⟨wordHead,firstWord,moveWord,backWord,emitWord,restoreWord⟩

def moving (k : Kind) (sp old off : Nat) :=
  [(sp-8,sp),(cursor,cursor+8),(k.fresh off,k.fresh off+k.bytes old)]

def Relocated (k : Kind) (s : State) (sp old ptr cap off : Nat) (t : State) : Prop :=
  t.regs 4 = s.regs 4 ∧ t.regs 7 = s.regs 7 ∧
  t.regs k.sizeReg = s.regs k.sizeReg ∧ t.regs k.restored = s.regs k.restored ∧
  t.regs 3 = BitVec.ofNat 64 (k.fresh off) ∧
  Pool t.mem (k.endOff off cap) ∧ MemFrame s.mem t.mem (moving k sp old off) ∧
  outBytes t.mem (k.fresh off) (k.bytes old) = outBytes s.mem ptr (k.bytes old)

theorem fixed (e : Space k sp d ptr old cap off m) :
    base ≤ k.fresh off ∧ k.fresh off + k.bytes old ≤ cursor ∧ cursor+8 ≤ sp-8 ∧
    k.endOff off cap < 2^47 ∧ 0 < k.fresh off ∧ k.fresh off < 2^47 := by
  have b := e.bounds
  have w := (k.places off).1
  have cf := e.fits
  have a := e.lo
  have c : cursor+8 ≤ bssEnd := by decide
  have lo : 0 < base := by decide
  have hi : cursor < 2^47 := by decide
  have li : limit < 2^47 := by decide
  omega

theorem Code.relocate (c : Code k) (e : Space k sp d ptr old cap off s.mem)
    (pc : s.rip = BitVec.ofNat 64 k.pick) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (hn : s.regs k.sizeReg = BitVec.ofNat 64 (k.bytes cap)) (h6 : s.regs 6 = BitVec.ofNat 64 old)
    (hs : s.regs k.src = BitVec.ofNat 64 ptr) (h : k.Meta s) :
    ReachesRet image (BitVec.ofNat 64 k.emit) s (Relocated k s sp old ptr cap off) := by
  obtain ⟨lft,rgt,cut,top,nonzero,live⟩ := fixed e
  have low : 0x227da0+8 ≤ base := by decide
  have diff : base+off ≤ k.fresh off := (k.places off).1
  have high := e.hi
  by_cases zero : old = 0
  · subst old
    refine (c.initial s _ _ pc hn h6 h e.pos e.fits e.pool.endAt e.pool.cnt).mono ?_
    rintro t ⟨t4,t7,tn,th,t3,mt⟩
    refine ⟨t4,t7,tn,th,t3,?_⟩
    rw [mt]
    have f := memFrame_writeLE' s.mem cursor 8 (k.endOff off cap)
    refine ⟨e.pool.advance f (by simp;omega) e.fits ?_,f.mono ?_,?_⟩
    · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
    · simp [moving];intros;omega
    · rw [k.zero];rfl
  have hsp : s.mem.accessible (sp-8) 8 true := accessible_mono _ e.stack (by omega) (by omega)
  obtain ⟨p0,p1⟩ := e.prior (by omega)
  refine chain (c.move s sp cap old off pc h4 hn h6 h (by omega) e.grows e.fits
    e.pool.endAt e.pool.cnt e.pool.got.1 e.pool.got.2 e.lo (by omega) hsp) ?_
  rintro t pt ⟨t4,t7,t6,t2,t3,t15,t12,tk,mt⟩
  refine chain (memcpy t pt _ _ _ _ _ t7 (t6.trans hs) t2 t4 (by omega) (by omega) (by omega)
    (by rw [mt]; exact e.pool.wr lft (by omega)) (by rw [mt]; exact e.pool.rd p0 (by omega))
    (by omega) (by omega) k.live
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by have := k.live;omega)])
    (by rw [mt];exact accessible_read_of_write _ hsp)) ?_
  rintro u pu ⟨_,u4,su,mu⟩
  refine (c.back u _ pu (su.r3.trans t3) nonzero live).mono ?_
  rintro v ⟨v4,v7,vn,vk,v3,mv⟩
  refine ⟨by rw [v4,u4,h4,Nat.sub_add_cancel (by omega)],
    v7.trans (su.r15.trans t15),vn.trans (su.r12.trans t12),vk.trans ((k.stays su).trans tk),
    v3.trans (su.r3.trans t3),?_⟩
  rw [mv,mu,mt]
  have f0 := memFrame_writeLE' s.mem cursor 8 (k.endOff off cap)
  have f1 := memFrame_writeLE' (s.mem.writeLE cursor 8 (k.endOff off cap)) (sp-8) 8 k.after
  have f2 := copy_frame ((s.mem.writeLE cursor 8 (k.endOff off cap)).writeLE (sp-8) 8 k.after)
    (k.fresh off) ptr (k.bytes old)
  have fm := f0.trans f1 (rs'' := [(cursor,cursor+8),(sp-8,sp)]) (by simp;intros;omega)
  have fw := fm.trans f2 (rs'' := moving k sp old off) (by simp [moving];intros;omega)
  refine ⟨e.pool.advance fw (by simp [moving];omega) e.fits ?_,fw,?_⟩
  · rw [f2.readLE _ _ (by simp;omega),f1.readLE _ _ (by simp;omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [out_copy,bytes_frame fm _ _ (by simp;omega)]

end Arena
end HarnessX86.Process
