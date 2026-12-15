import HarnessX86.PFrame
import HarnessX86.PSet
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

def Code.lastReg (c : Code) := if c.n=16 then 5 else if c.n=24 then 15 else 13

def EndPair (c : Code) (s : State) (b x : Span) :=
  s.regs c.lastReg=BitVec.ofNat 64 (rear b x c.n)

theorem Carried.last (a : Carried c s b x) (h : Real c) : EndPair c s b x := by
  rcases h with rfl|rfl|rfl
  · exact (show carried16 s b x from a).2.2.2
  · exact (show carried24 s b x from a).2.2
  · exact (show carried32 s b x from a).2.2.2.2

def stage (c : Code) (m : Memory) (sp : Nat) (b x : Span) (i : Nat) :=
  let swap := if c.n=16 then swapped16 else if c.n=24 then swapped24 else swapped32
  swap (mark c m sp b i) (sp+c.o) b x (revBytesNat 4 i)

theorem stage_ok (m : Memory) (sp : Nat) (b x : Span) (i : Nat) (h : Real c) :
    MemFrame (mark c m sp b i) (stage c m sp b x i) [(sp+c.o,sp+c.o+64)] ∧
    Bank (stage c m sp b x i) (sp+c.o) (Spec.SHA256.blockWords (shape c.n b x (revBytesNat 4 i))) := by
  have ht : revBytesNat 4 i<2^32 := rev_bound _ _
  rcases h with rfl|rfl|rfl
  · exact ⟨swapFrame16 _ _ _ _ _,swapOk16 _ _ _ _ _ ht⟩
  · exact ⟨swapFrame24 _ _ _ _ _,swapOk24 _ _ _ _ _ ht⟩
  · exact ⟨swapFrame32 _ _ _ _ _,swapOk32 _ _ _ _ _ ht⟩

theorem stage_run (h : Real c) (pc : s.rip=BitVec.ofNat 64 c.inner)
    (e : Safe c s.mem sp) (pre : Fixed c s.mem sp b stop) (a : Active c s sp i b x v) (hi : i<2^32) :
    ReachesRet image (BitVec.ofNat 64 c.sc.head) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧ Warm c t v ∧ EndPair c t b x ∧
      (c.n≠16 → t.regs c.counter=BitVec.ofNat 64 i ∧
        t.regs (if c.n=24 then 12 else 5)=BitVec.ofNat 64 (front b (revBytesNat 4 i))) ∧
      t.mem=stage c s.mem sp b x i := by
  obtain ⟨h4,ci,w,z,h0,hz,z0,val⟩ := a
  have lo := e.lo
  have hw : s.mem.accessible sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  have l := val.last h
  rcases h with rfl|rfl|rfl
  · refine (set16 s sp i z b x stop pc h4 ci h0 hz z0 hi e.al e.hi hw pre val).mono ?_
    rintro t ⟨t4,t0,g,k,m⟩
    refine ⟨t4,t0,?_,k.trans l,fun ne => False.elim (ne rfl),m⟩
    intro hn
    obtain ⟨w14,w15,w12,w13⟩ := w hn
    exact ⟨(g 14 (by decide)).trans w14,(g 15 (by decide)).trans w15,
      (g 12 (by decide)).trans w12,(g 13 (by decide)).trans w13⟩
  · refine (set24 s sp i z b x stop pc h4 ci h0 hz z0 hi e.al e.hi hw pre val).mono ?_
    rintro t ⟨t4,t0,t1,t2,k,m⟩
    exact ⟨t4,t0,fun hn => False.elim ((by decide : b24.n≠16) hn),k.trans l,
      fun _ => ⟨t1.trans ci,t2⟩,m⟩
  · refine (set32 s sp i z b x stop pc h4 ci h0 hz z0 hi e.al e.hi hw pre val).mono ?_
    rintro t ⟨t4,t0,t1,t2,k,m⟩
    exact ⟨t4,t0,fun hn => False.elim ((by decide : b32.n≠16) hn),k.trans l,
      fun _ => ⟨t1.trans ci,t2⟩,m⟩

def mixIn (n : Nat) (b x : Span) (i : Nat) :=
  b.part 0 18 ++ Spec.toByte i 4 ++ x.value n ++ b.part (22+n) (42-n)

theorem toRounds (h : Real c) (pc : s.rip=BitVec.ofNat 64 c.inner)
    (e : Safe c s.mem sp) (pre : Fixed c s.mem sp b stop) (keys : Keys c s.mem sp v)
    (a : Active c s sp i b x v) (hi : i<2^32) :
    ReachesRet image (BitVec.ofNat 64 c.rounds.done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem (c.hot sp) ∧ EndPair c t b x ∧
      Link c sp b t i ∧ mirrors c.rounds t ∧ W32.inRegs c.rounds t (result v (mixIn c.n b x i)) := by
  refine chain (stage_run h pc e pre a hi) ?_
  rintro t tp ⟨t4,t0,w,p,r,m⟩
  have l := h.compressor
  have off := l.offset
  have place := l.place.1
  have acc : c.acc=c.target+256 := rfl
  obtain ⟨f,g,u⟩ := mark_ok c s.mem sp b hi l.toLayout
  obtain ⟨q,y⟩ := stage_ok s.mem sp b x i h
  rw [← m] at q y
  have fs := f.trans q (rs'':=c.hot sp) (by simp [Code.hot];intros;omega)
  have link : Link c sp b t i := by
    have mlo : c.metaAt≤52 := by rcases l.sizes with e|e|e <;> simp [Code.metaAt,e]
    refine ⟨⟨?_,?_,fun e => ?_⟩,fun e => ?_,r⟩
    · rw [q.readLE _ _ (by simp;omega),g.1]
    · rw [q.readLE _ _ (by simp;omega),g.2.1]
    · rw [q.readLE _ _ (by simp;omega),g.2.2 e]
    · rw [q.readLE _ _ (by simp;omega),u e]
  have et := e.hot fs
  refine (l.correct tp t4 t0 e.lo e.hi et.wr et.rom (keys.hot h fs) w y).mono ?_
  rintro j ⟨j4,k,jf,al,res⟩
  have live : c.lastReg ∈ c.rounds.live := by rcases h with rfl|rfl|rfl <;> decide
  rw [shape,leBytes_rev] at res
  exact ⟨j4,fs.trans jf (fun a n o => ⟨o,hot_of_tmp c a n o⟩),(k _ live).trans p,
    link.pass h k jf,al,res⟩

end Sha.Portable
end HarnessX86.Process
