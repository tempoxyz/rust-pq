import HarnessX86.ISwap
import HarnessX86.IFacts
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}
variable {z : Args}

def pairBytes (z : Args) (m : Memory) :=
  between (adrs m z.addr) (outBytes m z.l 16) (outBytes m z.r 16)

structure Held (z : Args) (s t : State) : Prop where
  frame : MemFrame s.mem t.mem [(z.sp,z.sp+352)]
  saved : slots s t.mem (z.sp+304) pushes
  dst : t.mem.readLE (z.sp+40) 8=z.d

def workspace (sp : Nat) := [(sp,sp+40),(sp+48,sp+304)]

theorem Held.pass (h : Held z s t) (f : MemFrame t.mem u.mem (workspace z.sp)) :
    Held z s u :=
  ⟨h.frame.trans f (by simp [workspace];intros;omega),h.saved.frame f (by simp [pushes,workspace]),
    (f.readLE _ _ (by simp [workspace])).trans h.dst⟩

theorem lead (e : Room z s.mem) (pc : s.rip=0x20b0e0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z s) :
    ReachesRet image 0x20b260 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+128) ∧ t.regs 6=BitVec.ofNat 64 z.ctx ∧
      t.regs 0=16#64 ∧ Held z s t ∧
      Bank t.mem (z.sp+48) (Spec.SHA256.blockWords (pairBytes z s.mem)) := by
  refine chain (start e pc h4 r) ?_
  rintro t tp ⟨hr,t3,mt⟩
  obtain ⟨f,sl,dd,hb,hw⟩ := startup e mt
  have g : Held z s t := ⟨f,sl,dd⟩
  refine chain (clear t z.sp tp hr.1 e.hi ((f.accessible _ _ _).trans e.stack)) ?_
  rintro u up ⟨regs,xmm,fu⟩
  have gu : Held z s u := g.pass (fu.mono (by simp [workspace];intros;omega))
  have b : (headAt u.mem z.sp).part 0 24=(adrs s.mem z.addr).compress ++ (z.left s.mem).part 0 2 := by
    unfold headAt Span.part at *
    rw [bytes_frame fu _ _ (by simp <;> omega)];exact hb
  have ru : Carried u z.sp z.ctx (z.left s.mem) (z.right s.mem) := by
    unfold Carried at *;rw [regs,xmm];exact hr
  refine (encode u z.sp z.ctx _ _ (revBytesNat 8 (s.mem.readLE z.addr 8)) up ru
    (by rw [regs,t3]) (rev_bound _ _) (by rw [fu.readLE _ _ (by simp <;> omega),hw]) e.hi
    ((gu.frame.accessible _ _ _).trans e.stack)).mono ?_
  rintro v ⟨v4,v6,v0,mv⟩
  obtain ⟨fv,bv⟩ := bank u.mem (z.sp+48) (headAt u.mem z.sp) (z.left s.mem) (z.right s.mem)
  rw [← mv] at fv bv
  rw [reshape _ _ _ b] at bv
  exact ⟨v4,v6,v0,gu.pass (fv.mono (by simp [workspace];intros;omega)),bv⟩

theorem expand (e : Room z s.mem) (pc : s.rip=0x20b0e0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+352)) (r : Registers z s) :
    ReachesRet image 0x20b2af s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+128) ∧ t.regs 6=BitVec.ofNat 64 z.ctx ∧ Held z s t ∧
      Bank t.mem (z.sp+48) (schedule (pairBytes z s.mem)) := by
  refine chain (lead e pc h4 r) ?_
  rintro t tp ⟨t4,t6,t0,g,b⟩
  have hi := e.hi
  refine (step20b260.correct (a:=z.sp+48) (sp:=z.sp+128)
    (by simp [sch20b260,Nat.add_assoc]) (by omega) tp t4 t0
    ((g.frame.accessible _ _ _).trans (accessible_mono _ e.stack (by omega) (by omega))) b).mono ?_
  rintro u ⟨u4,_,stable,fu,bu⟩
  exact ⟨u4,(stable 6 (by decide)).trans t6,g.pass (fu.mono (by simp [workspace];intros;omega)),bu⟩

end Sha.SmallPair
end HarnessX86.Process
