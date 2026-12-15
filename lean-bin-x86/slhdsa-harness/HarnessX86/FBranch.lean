import HarnessX86.FSplit
import HarnessX86.FHash
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

theorem HashCode.run (b : HashCode f l) (e : Space f z s.mem)
    (c : Core f z s) (pc : s.rip = BitVec.ofNat 64 l.one.head)
    (r0 : s.regs 0 = 0) (r15 : s.regs 15 = 0) (r14 : s.regs 14 = BitVec.ofNat 64 j)
    (init : sponge s.mem (z.sp+f.aa) = Spec.Keccak.initial)
    (d : Fields f z s.mem h) (hh : h < 2^32) (hj : j < 2^32) :
    ReachesRet image (BitVec.ofNat 64 f.up) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem (hashAreas f z.sp) ∧
      outBytes t.mem (z.sp+f.tmp) f.n = Spec.shake256 (transcript f l z h j s.mem) f.n := by
  refine bind (b.absorb e c pc r0 r15 r14 init d hh hj) ?_
  rintro t tp rt ⟨kt,ft,vt,pt⟩
  refine (b.squeeze (e.lane b.layout ft rt) (c.pass b.layout kt (Or.inr rfl)) tp pt).mono ?_
  rintro u ⟨ku,fu,vu⟩
  rw [vt] at vu
  exact ⟨kt.trans ku,ft.trans fu (fun _ _ o => ⟨o.2,o⟩),vu⟩

structure Branch (f : F) (left right : Lane) : Prop where
  split : Split f left right
  l : HashCode f left
  r : HashCode f right
  low : left.src=f.x ∧ left.dst=f.y
  be : 64 ≤ f.be
  high : right.src=f.y ∧ right.dst=f.x

theorem branch16 : Branch f16 f16L f16R :=
  ⟨split16,hashf16L,hashf16R,by decide,by decide,by decide⟩
theorem branch24 : Branch f24 f24L f24R :=
  ⟨split24,hashf24L,hashf24R,by decide,by decide,by decide⟩
theorem branch32 : Branch f32 f32L f32R :=
  ⟨split32,hashf32L,hashf32R,by decide,by decide,by decide⟩

variable {left right : Lane}

def preAreas (f : F) (sp : Nat) :=
  [(sp+8,sp+16),(sp+f.aa,sp+f.aa+208)]

structure Fixed (f : F) (z : Args) (m : Memory) : Prop where
  layer : m.readLE (z.sp+36) 4 = revBytesNat 4 z.layer
  tree : m.readLE (z.sp+f.be) 8 = revBytesNat 8 z.tree
  typ : m.readLE (z.sp+32) 4 = revBytesNat 4 Spec.FORS_TREE
  kp : m.readLE (z.sp+28) 4 = revBytesNat 4 z.kp

theorem Branch.run (b : Branch f left right) (e : Space f z s.mem)
    (c : Core f z s) (pc : s.rip = BitVec.ofNat 64 f.load)
    (hc : s.regs f.hreg = BitVec.ofNat 64 h) (r15 : s.regs 15 = BitVec.ofNat 64 j)
    (d : Fixed f z s.mem) (hh : h < 14) (hj : j < 2^32)
    (prof : Profile f p z) :
    ReachesRet image (BitVec.ofNat 64 f.up) s fun t =>
      Core f z t ∧ t.regs 14 = BitVec.ofNat 64 (j/2) ∧
      MemFrame s.mem t.mem ((z.sp+8,z.sp+16) :: hashAreas f z.sp) ∧
      t.mem.readLE (z.sp+8) 8 = h+1 ∧
      outBytes t.mem (z.sp+f.tmp) f.n =
        Spec.H p (outBytes s.mem z.seed f.n) {z.address with word2:=h+1,word3:=j/2}
          (Auth.pair j (outBytes s.mem (z.sp+f.x) f.n) (outBytes s.mem (z.sp+f.y) f.n)) := by
  have g := b.l.layout
  have lo := e.lo
  have hi := e.hi
  have := g.low
  have := g.between
  have := g.above
  have := g.be
  have := b.be
  have := g.along
  have := g.xy
  have := g.apart
  have := g.tmp
  have seed := e.seedAway
  have fr : f.frame = f.acc+264 := rfl
  have code : HashCode f (choose left right j) := by unfold choose;split;exact b.l;exact b.r
  refine bind (b.split s z.sp h j pc c.stack hc r15 hh hj e.align (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨t3,t4,t5,t12,t13,t14,t15,t0,mt⟩
  rw [zeroBlocks_ok] at mt
  have ct : Core f z t := by
    refine ⟨t4.trans c.stack,t13.trans c.seed,t5.trans c.height,?_,?_⟩
    · rw [← c.ar];rcases g.ar with eq|eq <;> rw [eq] <;> assumption
    · rw [← c.br];rcases g.br with eq|eq <;> rw [eq] <;> assumption
  have ft : MemFrame s.mem t.mem (preAreas f z.sp) := by
    rw [mt]
    exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp [preAreas] <;> intros <;> omega)
  have et := e.worked (ft.mono (by simp [preAreas,work];intros;omega)) rt
  have dt : Fields f z t.mem (h+1) := by
    refine ⟨(ft.readLE _ _ ?_).trans d.layer,(ft.readLE _ _ ?_).trans d.tree,
      (ft.readLE _ _ ?_).trans d.typ,(ft.readLE _ _ ?_).trans d.kp,?_⟩
    all_goals first | (simp [preAreas];omega) | rw [mt,readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  refine (code.run et ct tp t0 t15 t14 (by rw [mt];exact init_sponge ..) dt (by omega) (by omega)).mono ?_
  rintro u ⟨ku,fu,vu⟩
  refine ⟨ct.pass g ku (Or.inr rfl),(ku 14 (by decide) (by decide)).trans t14,
    ft.trans fu (by simp [preAreas,hashAreas,block];intros;omega),
    (fu.readLE _ _ (by simp [hashAreas,block];omega)).trans dt.height,vu.trans ?_⟩
  simp only [Spec.H,prof.family,prof.width,transcript,preimage,bytes_frame ft z.seed f.n (by simp [preAreas];omega)]
  unfold choose Auth.pair
  split
  · rw [b.low.1,b.low.2,bytes_frame ft _ _ (by simp [preAreas];omega),bytes_frame ft _ _ (by simp [preAreas];omega)]
  · rw [b.high.1,b.high.2,bytes_frame ft _ _ (by simp [preAreas];omega),bytes_frame ft _ _ (by simp [preAreas];omega)]

end Forest
end HarnessX86.Process
