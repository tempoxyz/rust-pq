import HarnessX86.RPath
import HarnessX86.RPublish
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

structure Code (r : R) : Prop where
  leaf : Leaf r
  authPath : Path r
  publish : Publish r
  quit : Return r

def root (p : Spec.Params) (r : R) (z : Args) (m : Memory) (a : Nat) :=
  Spec.xmssPkFromSig p z.kp (signature r z m) (outBytes m a r.n) (seedBytes r z m) z.address

theorem rootEq (p : Spec.Params) (v : Profile r p) (ht : p.hp = z.hp) :
    root p r z m a = Spec.climb p (wRoot r p z m a) z.kp z.kp (auth r z m) z.hp (seedBytes r z m) (treeAdr z) := by
  have eq : r.sigLen z.hp = r.count*r.n+z.hp*r.n := Nat.add_mul _ _ _
  simp only [root,Spec.xmssPkFromSig,signature,v.size,v.width,ht,eq]
  rw [← out_take _ _ _ _ (by omega),← out_drop _ _ _ _ (by omega),Nat.add_sub_cancel_left,
    List.take_of_length_le (by rw [out_len];omega)]
  rfl

theorem Code.compute (c : Code r) (p : Spec.Params) (prof : Profile r p) (ht : p.hp = z.hp)
    (e : Inputs r z s.mem off a) (pc : s.rip = BitVec.ofNat 64 r.pc) (h : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.finish) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ t.mem.readLE (z.sp+r.d) 8 = z.d ∧ spillAt r z s t.mem ∧
      MemFrame s.mem t.mem (inner r z.sp off) ∧
      (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem (z.sp+r.tmp) r.n = root p r z s.mem a := by
  have b := c.authPath
  have lo := e.space.lo
  have hi := e.space.hi
  have bot := codeLo.2.2
  have got := codeLo.2.1
  have fr : r.frame = r.acc+264 := rfl
  refine bind (c.leaf.correct p prof e pc h) ?_
  rintro t tp rt ⟨at',sl,st,ft,⟨last,lb,ub,pool⟩,val⟩
  have et := e.space.inner ft rt
  refine chain (b.up t z tp at' sl e.height.1 e.height.2 et.kp e.sigTop (by omega)
    (et.wr (by omega) (by omega))) ?_
  rintro u up ⟨wu,mu⟩
  have state := cacheOK b.geo sl et e.sig.1 ((ft.accessible _ _ _).trans e.sigRd) e.sigTop e.height.2
  rw [← mu] at state
  obtain ⟨eu,fu,vu⟩ := state
  have f := ft.trans fu (rs'' := inner r z.sp off) (by simp [inner,stackPart];intros;omega)
  have seed : seedBytes r z u.mem = seedBytes r z s.mem := bytes_frame f _ _ e.seed.out
  have auth0 : auth r z u.mem = auth r z s.mem := by
    have eq : r.sigLen z.hp = r.count*r.n+z.hp*r.n := Nat.add_mul _ _ _
    exact bytes_frame f _ _ (e.sig.out.of_sub (by omega) (by omega))
  have go1 := b.iterate eu up wu p prof e.height.1 z.hp (Nat.le_refl _)
  simp only [ite_true] at go1
  refine go1.mono ?_
  rintro w ⟨vw,fw,out⟩
  have ff := fu.trans (trailFits b.lay fw) (rs'' := stackPart r z.sp) (fun _ _ o => ⟨o,o⟩)
  rw [vu,val,auth0,seed,← rootEq p prof ht] at out
  exact ⟨vw.1,(fw.readLE _ _ (b.geo.dis z.sp).1).trans eu.d,slots.frame st ff (by simp [stackPart,pushes]),
    ft.trans ff (by simp [inner,stackPart];intros;omega),⟨last,lb,ub,
      pool.pass ff (by simp [stackPart];omega) (by simp [stackPart];omega)⟩,out⟩

end Recovery
end HarnessX86.Process
