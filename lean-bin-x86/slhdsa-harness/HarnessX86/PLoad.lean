import HarnessX86.PRead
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
variable {z : Batch}

theorem readBlock (h : Real c) (e : Valid z c s.mem) (hj : j<z.total)
    (pc : s.rip=BitVec.ofNat 64 c.outer) (r : Outer c z s j)
    (g : Args c z s.mem) (w : Warm c s v)
    (fa : s.mem.readLE (z.first+4*j) 4=start)
    (la : s.mem.readLE (z.last+4*j) 4=stop) :
    ReachesRet image (BitVec.ofNat 64 (if start<stop then c.hit else c.skip)) s fun t =>
      Picked c z t j start stop ∧ Warm c t v ∧ MemFrame s.mem t.mem (c.scratch z.sp) := by
  obtain ⟨h4,h6,h1,ix,ex⟩ := r
  have lo := e.lo
  have hj' := e.countLt
  have ne := e.ne hj
  have top := e.top
  have ptr : z.atBlock j<2^47 := by unfold Batch.atBlock;omega
  have hs' : start<2^32 := by rw [← fa];exact readLE_lt _ _ _
  have he' : stop<2^32 := by rw [← la];exact readLE_lt _ _ _
  have hw : s.mem.accessible z.sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  have d := e.stack
  have a := e.firstSp
  have b := e.lastSp
  unfold Code.frame at d a b
  have nd : z.sp+c.acc≤z.blocks ∨ z.blocks+64*z.total≤z.sp-8 := by omega
  have nf : z.sp+c.acc≤z.first ∨ z.first+4*z.total≤z.sp-8 := by omega
  have nl : z.sp+c.acc≤z.last ∨ z.last+4*z.total≤z.sp-8 := by omega
  have pass {t : State} (m : t.mem=pickMem c s.mem z j start stop) :=
    (show MemFrame s.mem t.mem (c.scratch z.sp) by rw [m];exact pick_frame _ _ _ _ _ h)
  have same {t : State} (m : t.mem=pickMem c s.mem z j start stop) (p k : Nat)
      (small : p+k≤64) :
      t.mem.readLE (z.atBlock j+p) k=s.mem.readLE (z.atBlock j+p) k :=
    (shrink h (pass m)).readLE _ _ (by simp;omega)
  rcases h with rfl|rfl|rfl
  · have rp := (show args16 z s.mem from g).2.2.2
    refine (read16 s z j start stop pc h4 h6 h1 ix rp hj e.countLt
      e.hi e.top e.firstHi e.lastHi nd nf nl hw e.blocks e.first e.last fa la hs' he').mono ?_
    rintro t ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,gs,m⟩
    refine ⟨?_,?_,pass m⟩
    · change picked16 z t j start stop
      unfold picked16
      simp (disch := decide) only [same m]
      refine ⟨x0,x1,x2,x3,?_,x4,x5,x6,x7,x8,x9,?_,?_,?_,?_⟩
      all_goals
        rw [m]
        simp [pickMem,b16]
        repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
        rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by first | exact readLE_lt _ _ _ | omega)]
    · intro hn
      obtain ⟨w14,w15,w12,w13⟩ := w hn
      exact ⟨(gs 14 (by decide)).trans w14,(gs 15 (by decide)).trans w15,
        (gs 12 (by decide)).trans w12,(gs 13 (by decide)).trans w13⟩
  · obtain ⟨h2,h9⟩ := ex (by decide)
    refine (read24 s z j start stop pc h4 h6 h1 ix h2 h9 hj e.countLt
      e.hi e.top e.firstHi e.lastHi nd nf nl hw e.blocks e.first e.last fa la hs' he').mono ?_
    rintro t ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,m⟩
    refine ⟨?_,fun ne => False.elim ((by decide : b24.n≠16) ne),pass m⟩
    · change picked24 z t j start stop
      unfold picked24
      simp (disch := decide) only [same m]
      refine ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,?_⟩
      all_goals
        rw [m]
        simp [pickMem,b24]
        repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
        rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by first | exact readLE_lt _ _ _ | omega)]
  · obtain ⟨h2,h9⟩ := ex (by decide)
    refine (read32 s z j start stop pc h4 h6 h1 ix h2 h9 hj e.countLt
      e.hi e.top e.firstHi e.lastHi nd nf nl hw e.blocks e.first e.last fa la hs' he').mono ?_
    rintro t ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,m⟩
    refine ⟨?_,fun ne => False.elim ((by decide : b32.n≠16) ne),pass m⟩
    · change picked32 z t j start stop
      unfold picked32
      simp (disch := decide) only [same m]
      refine ⟨x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,?_,?_⟩
      all_goals
        rw [m]
        simp [pickMem,b32]
        repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
        rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by first | exact readLE_lt _ _ _ | omega)]
end Sha.Portable
end HarnessX86.Process
