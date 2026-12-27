import HarnessX86.LEntry
import HarnessX86.LEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def keptAt (r : Shape) (z : Args) (s : State) (m : Memory) :=
  slots s m (z.sp+r.slot) Recovery.pushes

theorem before (l : Layout r) (s : State) (z : Args) (lo : bssEnd+3880≤z.sp) (hd : z.d<2^47)
    (hp : z.hp≤9) :
    let m := preMem r s z
    MemFrame s.mem m [(z.sp-8,z.sp+r.frame-8)] ∧ keptAt r z s m ∧
      Book r z m ∧ m.readLE (z.sp-8) 8=r.digit := by
  intro m
  have ht := l.apart
  have u := l.fits
  have g := l.dist
  have j := l.probe
  have rt := l.digit
  unfold Shape.buf at u
  let f0 := spill_frame s (z.sp+r.slot) Recovery.pushes
  have f : MemFrame (spill s (z.sp+r.slot) Recovery.pushes) m [(z.sp-8,z.sp+r.slot)] := by
    unfold m preMem
    iterate 4 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  refine ⟨f0.trans f ?_,(spill_ok _ _ _).frame f ?_,⟨?_,?_⟩,?_⟩
  · simp [Recovery.pushes];intros;omega
  · simp
  all_goals
    dsimp only [m,preMem]
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]

structure ListAt (r : Shape) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) : Prop where
  pointer : m.readLE (z.sp+r.vec+8) 8=ptr
  len : m.readLE (z.sp+r.vec+16) 8=r.l
  vals : Values m ptr ds
  size : ds.length=r.l
  rd : m.accessible ptr (4*r.l) false
  lo : Arena.base≤ptr
  hi : ptr+4*r.l≤cursor

theorem ListAt.pass (v : ListAt r z m ptr ds) (f : MemFrame m m1 rs)
    (a : Outside (z.sp+r.vec) 24 rs) (b : Outside ptr (4*r.l) rs) : ListAt r z m1 ptr ds :=
  ⟨(f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.pointer,
    (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.len,v.vals.pass f (by rw [v.size];exact b),
    v.size,(f.accessible _ _ _).trans v.rd,v.lo,v.hi⟩

theorem enter (h : Real r) : Enter r := by
  rcases h with rfl|rfl|rfl
  · exact enter16
  · exact enter24
  · exact enter32

theorem firstCall (h : Real r) (e : Inputs r z s.mem pk off a)
    (pc : s.rip=BitVec.ofNat 64 r.pc) (rgs : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.digit) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ early r z t ∧ Book r z t.mem ∧
      keptAt r z s t.mem ∧ MemFrame s.mem t.mem (inner r z off) ∧
      ∃ last ptr, off≤last ∧ last≤off+3072 ∧ Pool t.mem last ∧
        ListAt r z t.mem ptr (Digits.digits (outBytes s.mem a r.n)) := by
  have l := layout h
  have v := e.env
  have lo := v.lo
  have hi := v.hi
  have d := v.top
  have n : 16≤r.n := l.known.shape.min
  have g := l.dist
  have f0 : r.vec+24+4288=r.slot := l.fits
  have w := l.apart
  have al := v.align
  have ht := v.height.2
  have sb := length_bounds l ht
  have sh := v.sigTop
  obtain ⟨bot,got,ce⟩ := bounds
  refine chain (enter h s z a pc rgs lo hi (by omega) (by omega) v.layer v.kp
    sb.2.1 (v.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,early,mem⟩
  have bf := before l s z lo (by omega) ht
  dsimp only at bf
  rw [← mem] at bf
  obtain ⟨ft,st,bt,ra⟩ := bf
  have et : Digits.Space t.mem (z.sp-128) off :=
    ⟨by omega,by omega,by omega,(ft.accessible _ _ _).trans (v.wr (by omega) (by omega)),
      e.pool.pass ft (by simp;omega) (by simp;omega)⟩
  have da := e.msg
  unfold Away at da
  have src : Digits.Source t.mem (z.sp-128) off a r.dig.n (outBytes s.mem a r.n) := by
    rw [l.width]
    exact ⟨e.msgTop,by omega,(ft.accessible _ _ _).trans e.msgRd,bytes_frame ft _ _ (by simp;omega),out_len ..⟩
  have ra' : z.sp-128+120=z.sp-8 := by omega
  refine (l.digits.run t (z.sp-128) (z.sp+r.vec) a off r.digit _ et src tp (by rw [ra',t4]) t7 t6
    (by omega) (by omega) ((ft.accessible _ _ _).trans (v.wr (by omega) (by omega)))
    e.budget l.digit (by rw [ra',ra])).mono ?_
  rintro b ⟨regs,stack,⟨ptr,cap,last,lb,ub,pl,pool,words⟩,fb⟩
  have scl : (Digits.digits (outBytes s.mem a r.n)).length=r.l := by
    rw [Digits.digits_length,out_len];rfl
  have bound := words.fits
  rw [scl] at bound
  have pos : 0<r.l := l.known.shape.pos
  have addr := words.right pool (by omega)
  have f := ft.trans fb (rs'' := inner r z off) (by simp [inner,Digits.writes];intros;omega)
  rw [show z.sp-128+128=z.sp by omega] at stack
  refine ⟨stack,early.pass h regs,bt.pass fb ?_ ?_,slots.frame st fb ?_,f,last,ptr,lb,ub,pool,
    ⟨words.pointer,words.len.trans scl,words.values,scl,pool.rd addr.1 ?_,addr.1,?_⟩⟩
  all_goals (try simp [Digits.writes,Recovery.pushes]) <;> omega

end Sha.Recover
end HarnessX86.Process
