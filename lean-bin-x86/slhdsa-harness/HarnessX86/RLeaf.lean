import HarnessX86.RReady
import HarnessX86.RSqueeze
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

structure Leaf (r : R) : Prop where
  front : Front r
  final : Final r
  width : r.n = 16 ∨ r.n = 24 ∨ r.n = 32

theorem leaf16 : Leaf v16 := ⟨front16,final16,by decide⟩
theorem leaf24 : Leaf v24 := ⟨front24,final24,by decide⟩
theorem leaf32 : Leaf v32 := ⟨front32,final32,by decide⟩

def wRoot (r : R) (p : Spec.Params) (z : Args) (m : Memory) (a : Nat) :=
  Spec.wotsPkFromSig p (wSig r z m) (outBytes m a r.n) (seedBytes r z m) z.address

theorem Leaf.correct (c : Leaf r) (p : Spec.Params) (hp : Profile r p)
    (e : Inputs r z s.mem off a) (pc : s.rip = BitVec.ofNat 64 r.pc) (h : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.path) s fun t =>
      After r z t ∧ StableSlots r z t.mem ∧ spillAt r z s t.mem ∧
      MemFrame s.mem t.mem (inner r z.sp off) ∧
      (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem (z.sp+r.tmp) r.n = wRoot r p z s.mem a := by
  have b := c.front.loop
  have l := b.layout
  have k := b.protectedSlots
  have lo := e.space.lo
  obtain ⟨_,got,bot⟩ := codeLo
  refine bind (c.front.openLoop c.width e pc h) ?_
  rintro t tp rt ⟨v,sl,st,ft,⟨last,lb,ub,pool⟩,⟨q,dt⟩,pos,feed⟩
  have te := e.space.inner ft rt
  refine bind (b.loop te dt v tp p hp r.count (by omega)) ?_
  rintro u up ru ⟨vu,fu,uf⟩
  simp only [ite_true] at up
  have ue := te.inner (innerStack (off := off) (respect l k fu)) ru
  have lastPos := b.finalPos dt p hp pos uf
  refine (c.final.run l ue vu.core.after up lastPos).mono ?_
  rintro w ⟨aw,fw,out⟩
  have f := fu.trans fw (rs'' := rowWrites r z.sp) (fun _ _ o => ⟨o,o⟩)
  have ff := respect l k f
  have dig := Digits.spec p hp.lg hp.l1 hp.l2 (by rw [hp.width];exact l.size)
    (outBytes s.mem a r.n) (by rw [out_len,hp.width])
  refine ⟨aw,sl.next l k f,slots.frame st ff (by simp [stackPart,pushes]),
    ft.trans ff (by simp [inner,stackPart,R.frame];intros;omega),⟨last,lb,ub,
      pool.pass ff (by simp [stackPart];omega) (by simp [stackPart];omega)⟩,out.trans ?_⟩
  apply wotsEq _ _ _ _ _ hp
  rw [dig,uf,feed]

end Recovery
end HarnessX86.Process
