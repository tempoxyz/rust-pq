import HarnessX86.PUpdate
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
variable {b x y : Span}

theorem pub (h : Real c) (s : State) (sp : Nat) (v : List Word) (z : W32.Vector)
    (pc : s.rip=BitVec.ofNat 64 c.rounds.done) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (e : Safe c s.mem sp) (key : Keys c s.mem sp v) (g : mirrors c.rounds s)
    (r : W32.inRegs c.rounds s z) :
    ReachesRet image (BitVec.ofNat 64 c.post) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable c.rounds.live s t ∧ Warm c t v ∧
      t.regs 0=BitVec.ofNat 64 (wordBE (W32.feed v z) 0) ∧
      t.regs c.lastD=BitVec.ofNat 64 (wordBE (W32.feed v z) (c.n/4-1)) ∧
      t.mem=emit s.mem (sp+c.o) (W32.feed v z) (c.n/4) := by
  have lo := e.lo
  have hi := e.hi
  have w := e.wr
  rcases h with rfl|rfl|rfl
  · change sp+664≤2^47 at hi
    change s.mem.accessible (sp-8) 672 true at w
    exact publish16 s sp v z pc h4 (by omega) (accessible_mono _ w (by omega) (by omega)) key g r
  · change sp+648≤2^47 at hi
    change s.mem.accessible (sp-8) 656 true at w
    refine (publish24 s sp v z pc h4 (by omega) (accessible_mono _ w (by omega) (by omega)) key g r).mono ?_
    rintro t ⟨t4,k,t0,td,mt⟩
    exact ⟨t4,k,fun hn => False.elim ((by decide : b24.n≠16) hn),t0,td,mt⟩
  · change sp+648≤2^47 at hi
    change s.mem.accessible (sp-8) 656 true at w
    refine (publish32 s sp v z pc h4 (by omega) (accessible_mono _ w (by omega) (by omega)) key g r).mono ?_
    rintro t ⟨t4,k,t0,td,mt⟩
    exact ⟨t4,k,fun hn => False.elim ((by decide : b32.n≠16) hn),t0,td,mt⟩

def Stamped (c : Code) (sp : Nat) (b : Span) (s : State) (tag : Nat) :=
  c.sites sp b tag s.mem ∧
    (c.n≠16 → s.regs (if c.n=24 then 12 else 5)=BitVec.ofNat 64 (front b tag))

theorem upd (h : Real c) (s : State) (sp i stop : Nat) (b x : Span)
    (pc : s.rip=BitVec.ofNat 64 c.post) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (sp+c.o) 4))
    (hd : s.regs c.lastD=BitVec.ofNat 64 (s.mem.readLE (sp+c.o+4*(c.n/4-1)) 4))
    (p : EndPair c s b x) (l : Link c sp b s i) (g : Fixed c s.mem sp b stop)
    (e : Safe c s.mem sp) (w : Warm c s v) (hi : i<stop) (hs : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=stop then c.finish else c.inner)) s fun t =>
      Active c t sp (i+1) b ⟨s.mem,sp+c.o⟩ v ∧
      Stamped c sp b t (revBytesNat 4 i) ∧ t.mem=s.mem := by
  obtain ⟨sites,small,large⟩ := l
  have lo := e.lo
  have top := e.hi
  have wr := e.wr
  rcases h with rfl|rfl|rfl
  · change sp+664≤2^47 at top
    change s.mem.accessible (sp-8) 672 true at wr
    have ci := small rfl
    refine (update16 s sp i stop b x pc h4 h0 hd p ci (show fixed16 s.mem sp b stop from g).1 hi hs
      (by omega) (accessible_read_of_write _ (accessible_mono _ wr (by omega) (by omega)))).mono ?_
    rintro t ⟨t4,ti,k,m,bt⟩
    refine ⟨⟨t4,ti,?_,bt⟩,⟨by rw [m];exact sites,fun hn => False.elim (hn rfl)⟩,m⟩
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := w hn
    exact ⟨(k 14 (by decide)).trans r14,(k 15 (by decide)).trans r15,
      (k 12 (by decide)).trans r12,(k 13 (by decide)).trans r13⟩
  · change sp+648≤2^47 at top
    change s.mem.accessible (sp-8) 656 true at wr
    obtain ⟨ci,tag⟩ := large (by decide)
    refine (update24 s sp i stop b x pc h4 h0 hd p ci (show fixed24 s.mem sp b stop from g).1 hi hs
      (by omega) (accessible_read_of_write _ (accessible_mono _ wr (by omega) (by omega)))).mono ?_
    rintro t ⟨t4,ti,k,m,bt⟩
    refine ⟨⟨t4,ti,?_,bt⟩,⟨by rw [m];exact sites,fun _ => (k 12 (by decide)).trans tag⟩,m⟩
    exact fun hn => False.elim ((by decide : b24.n≠16) hn)
  · change sp+648≤2^47 at top
    change s.mem.accessible (sp-8) 656 true at wr
    obtain ⟨ci,tag⟩ := large (by decide)
    refine (update32 s sp i stop b x pc h4 h0 hd p ci (show fixed32 s.mem sp b stop from g).1 hi hs
      (by omega) (accessible_read_of_write _ (accessible_mono _ wr (by omega) (by omega)))).mono ?_
    rintro t ⟨t4,ti,k,m,bt⟩
    refine ⟨⟨t4,ti,?_,bt⟩,⟨by rw [m];exact sites,fun _ => (k 5 (by decide)).trans tag⟩,m⟩
    exact fun hn => False.elim ((by decide : b32.n≠16) hn)

theorem Link.emit (h : Real c) (l : Link c sp b s i) (e : stable c.rounds.live s t)
    (f : MemFrame s.mem t.mem [(sp+c.o,sp+c.o+4*(c.n/4))]) : Link c sp b t i := by
  have off := h.compressor.offset
  have hi : c.metaAt≤52 := by rcases h.compressor.sizes with q|q|q <;> simp [Code.metaAt,q]
  obtain ⟨⟨u,v,z⟩,p,r⟩ := l
  refine ⟨⟨(f.readLE _ _ (by simp;omega)).trans u,(f.readLE _ _ (by simp;omega)).trans v,
    fun eq => (f.readLE _ _ (by simp;omega)).trans (z eq)⟩,fun eq =>
      (f.readLE _ _ (by simp;omega)).trans (p eq),?_⟩
  intro ne
  have live : c.counter∈c.rounds.live ∧ (if c.n=24 then 12 else 5)∈c.rounds.live := by
    rcases h with rfl|rfl|rfl
    · exact False.elim (ne rfl)
    all_goals decide
  exact ⟨(e _ live.1).trans (r ne).1,(e _ live.2).trans (r ne).2⟩

end Sha.Portable
end HarnessX86.Process
