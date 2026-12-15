import HarnessX86.RInputs
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

open Arena

structure Start (r : R) : Prop where
  ent : Enter r
  before : Before r
  dig : Digits.Code r.dig
  reg : r.seedR = 12 ∨ r.seedR = 15

structure ListAt (r : R) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) : Prop extends DigData r z m ptr ds where
  pointer : m.readLE (z.sp+r.vec+8) 8 = ptr
  len : m.readLE (z.sp+r.vec+16) 8 = r.count

def spillAt (r : R) (z : Args) (s : State) (m : Memory) := slots s m (z.sp+r.acc+208) pushes

theorem Start.call (c : Start r) (l : Layout r) (k : Slots r) (e : Inputs r z s.mem off a)
    (pc : s.rip = BitVec.ofNat 64 r.pc) (h : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.digit) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ Early r z t ∧ Book r z t.mem ∧ Pts r z t.mem ∧
      spillAt r z s t.mem ∧ MemFrame s.mem t.mem (inner r z.sp off) ∧
      ∃ last ptr, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last ∧
        ListAt r z t.mem ptr (Digits.digits (outBytes s.mem a r.n)) := by
  have lo := e.space.lo
  have hi := e.space.hi
  have d := e.top
  have n := l.positive
  have u := l.above
  have w := l.between
  have fr : r.frame=r.acc+264 := rfl
  have v : r.vec+24=r.bb := by have := l.room;unfold R.vec;omega
  have al := e.space.align
  have ht := e.height
  have sb := sized l ht.2
  have sh := e.sigTop
  obtain ⟨_,got,bot⟩ := codeLo
  refine chain (c.ent s z a pc h lo hi (by omega) (by omega) e.space.layer e.space.kp
    (by omega) (e.space.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,early,mem⟩
  have bf := c.before s z lo (by omega) (by omega) (by omega) (by omega)
  rw [← mem] at bf
  obtain ⟨ft,st,bt,ra⟩ := bf
  have et : Digits.Space t.mem (z.sp-128) off :=
    ⟨by omega,by omega,by omega,
      (ft.accessible _ _ _).trans (e.space.wr (by omega) (by omega)),
      e.pool.pass ft (by simp;omega) (by simp;omega)⟩
  have da := e.msg
  unfold Away at da
  have src : Digits.Source t.mem (z.sp-128) off a r.dig.n (outBytes s.mem a r.n) := by
    rw [l.n]
    refine ⟨e.msgTop,by omega,(ft.accessible _ _ _).trans e.msgRd,bytes_frame ft _ _ (by simp;omega),?_⟩
    simp [outBytes]
  have ra' : z.sp-128+120=z.sp-8 := by omega
  refine (c.dig.run t (z.sp-128) (z.sp+r.vec) a off r.digit _ et src tp (by rw [ra',t4]) t7 t6
    (by omega) (by omega) ((ft.accessible _ _ _).trans (e.space.wr (by omega) (by omega)))
    e.budget l.digit (by rw [ra',ra])).mono ?_
  rintro b ⟨regs,stack,⟨ptr,cap,last,lb,ub,pl,pool,words⟩,fb⟩
  have scl : (Digits.digits (outBytes s.mem a r.n)).length = r.count := by
    rw [Digits.digits_length];simp [outBytes,R.count]
  have bound := words.fits
  rw [scl] at bound
  have pos : 0 < r.count := by unfold R.count;omega
  have addr := words.right pool (by omega)
  have bs : MemFrame t.mem b.mem (safeArea r z.sp off) :=
    fb.mono (by simp [Digits.writes,safeArea];intros;omega)
  have f := ft.trans fb (rs'' := inner r z.sp off) (by simp [inner,Digits.writes];intros;omega)
  rw [show z.sp-128+128=z.sp by omega] at stack
  refine ⟨stack,early.pass regs c.reg,bt.step l k lo bs,(Pts.mk h.tree h.layer).pass f ?_,
    st.frame fb ?_,f,last,ptr,lb,ub,pool,⟨⟨words.values,scl,Digits.digits_le _,pool.rd addr.1 ?_,?_⟩,
      words.pointer,words.len.trans scl⟩⟩
  · simp [inner];omega
  · simp [Digits.writes,pushes];omega
  all_goals omega

end Recovery
end HarnessX86.Process
