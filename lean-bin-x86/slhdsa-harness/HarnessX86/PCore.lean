import HarnessX86.PInit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}

structure Compressor (c : Code) : Prop extends c.Layout where
  extend : W32.Step c.sc
  copy : Copy c
  init : Init c
  body : W32.Body c.rounds

theorem compressor16 : Compressor b16 :=
  ⟨Code.layout16,step20a750,copy16,init16,round20a7e0⟩
theorem compressor24 : Compressor b24 :=
  ⟨Code.layout24,step210b30,copy24,init24,round210bc0⟩
theorem compressor32 : Compressor b32 :=
  ⟨Code.layout32,step2172c0,copy32,init32,round217350⟩

theorem keepSaved {l : List Nat} (g : saved s t)
    (h : ∀ j, j∈l → j=3 ∨ j=5 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15) : stable l s t := by
  intro j hj
  rcases h j hj with rfl|rfl|rfl|rfl|rfl|rfl
  · exact g.r3
  · exact g.r5
  · exact g.r12
  · exact g.r13
  · exact g.r14
  · exact g.r15

def result (v : List Word) (bs : Bytes) :=
  W32.rounds (schedule bs) (W32.beginState v) 64

theorem Compressor.correct (q : Compressor c) (pc : s.rip=BitVec.ofNat 64 c.sc.head)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h0 : s.regs 0=16#64)
    (lo : 0x227db0≤sp-8) (hs : sp+c.acc≤2^47)
    (hw : s.mem.accessible (sp-8) (c.acc+8) true) (e : Constants s.mem)
    (keys : Keys c s.mem sp v) (warm : Warm c s v)
    (b : Bank s.mem (sp+c.o) (Spec.SHA256.blockWords bs)) :
    ReachesRet image (BitVec.ofNat 64 c.rounds.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable c.rounds.live s t ∧
      MemFrame s.mem t.mem (c.tmp sp) ∧ mirrors c.rounds t ∧ W32.inRegs c.rounds t (result v bs) := by
  have acc : c.acc=c.target+256 := rfl
  have off := q.offset
  have place := q.place.1
  have scp : sp+c.sc.up=sp+c.o+c.sc.down := by rw [q.sch.1];rfl
  have rcp : sp+c.rounds.up=sp+c.target+c.rounds.down := by rw [q.place.2];rfl
  refine chain (q.extend.correct scp (by omega) pc h4 (by rw [q.sch.2];exact h0)
    (accessible_mono _ hw (by omega) (by omega)) b) ?_
  rintro t tp ⟨t4,_,kt,f,bt⟩
  refine chain (q.copy t sp tp t4 (by omega) hs
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    (e.copy.frame f (by simp;omega))) ?_
  rintro u up ⟨u4,u7,u6,u2,g,mu⟩
  have wt := (f.accessible _ _ _).trans hw
  refine chain (moveBank t u sp (sp+c.target) (sp+c.o) 256 c.copied up u4 u7 u6 u2 mu
    (by omega) (by omega) q.retLo (by omega) (by omega) (by omega) (by omega) (by omega)
    (accessible_mono _ wt (by omega) (by omega)) (accessible_read_of_write _
      (accessible_mono _ wt (by omega) (by omega))) (accessible_mono _ wt (by omega) (by omega))
    (by rw [W32.sch_size];decide) bt) ?_
  rintro r rp ⟨r4,_,gr,fr,br⟩
  have z := f.trans fr (rs'':=c.tmp sp) (by simp [Code.tmp];intros;omega)
  have warmT : Warm c t v := by
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := warm hn
    obtain ⟨l12,l13,l14,l15⟩ := q.cold hn
    exact ⟨(kt 14 l14).trans r14,(kt 15 l15).trans r15,(kt 12 l12).trans r12,(kt 13 l13).trans r13⟩
  refine chain (q.init r sp v rp r4 (by omega) ((z.accessible _ _ _).trans (accessible_read_of_write _
    (accessible_mono _ hw (by omega) (by omega))))
    (keys.pass q.toLayout z (by simp [Code.tmp];omega)) (warmT.pass (g.trans gr))) ?_
  rintro j jp ⟨j4,ix,jk,mj,init⟩
  have zj : MemFrame s.mem j.mem (c.tmp sp) := by rw [mj];exact z
  refine (q.body.correct rcp (by omega) jp j4 ix init
    ((zj.accessible _ _ _).trans (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega))))
    (e.rom.frame zj (by simp [Code.tmp];omega)) (bs:=bs) (by rw [mj];exact br)).mono ?_
  rintro y ⟨y4,_,yk,my,al,st⟩
  have kst : stable c.rounds.live s t := fun i h => kt i (q.live i h).1
  have ktr : stable c.rounds.live t r := keepSaved (g.trans gr) (fun i h => (q.live i h).2)
  exact ⟨y4,kst.trans (ktr.trans (jk.trans yk)),by rw [my];exact zj,al,st⟩

end Sha.Portable
end HarnessX86.Process
