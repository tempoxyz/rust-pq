import HarnessX86.JArrange
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}
open Serialize (J)
variable {j0 : J} {q : SignF.Input} {caller : State} {ra : Nat}

/-- The caller's output header, return address and the original register
values, not the live values at any of the many nested CALLs. -/
structure Trailer (v : H) (sp out ra : Nat) (caller : State) (m : Memory) : Prop where
  lo : bssEnd+4096≤sp
  al : sp%16=0
  top : sp+v.s.frame≤out
  hi : out+24≤2^47
  stack : m.accessible (sp-120) (120+v.s.frame) true
  slot : m.accessible out 24 true
  saves : slots caller m (sp+v.s.save) Serialize.pushes
  back : m.readLE (sp+v.s.frame-8) 8=ra
  small : ra<2^47

abbrev used (v : H) (sp off : Nat) :=
  [(sp-4096,sp+v.s.save),(Arena.base+off,cursor+8)]

def writesTo (v : H) (sp out off : Nat) := (out,out+24)::used v sp off

theorem Trailer.pass (e : Trailer v sp out ra caller m)
    (f : MemFrame m m1 (used v sp off)) : Trailer v sp out ra caller m1 := by
  have := e.lo
  have := Append.consts
  exact ⟨e.lo,e.al,e.top,e.hi,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.slot,
    e.saves.frame f (by simp [used,Serialize.pushes];omega),
    (f.readLE _ _ (by simp [used,SignF.S.frame];omega)).trans e.back,e.small⟩

def args (q : SignF.Input) (p : Spec.Params) (fp hp : Nat) : Serialize.Args :=
  ⟨q.sp,p.forsSigBytes,fp,p.d*p.xmssSigBytes,hp,q.out⟩

def assembled (q : SignF.Input) (p : Spec.Params) (r : Bytes) := r++q.fors p++InputBytes q p

theorem sizes (c : Code v) (pr : Verify.Profile v.s.v p) :
    v.n≤p.forsSigBytes ∧ 8≤p.d*p.xmssSigBytes ∧ v.n+p.forsSigBytes+p.d*p.xmssSigBytes<50000 := by
  have w := c.width pr
  have a := pr.valid.k_pos
  have b := pr.valid.hp_pos
  have d := pr.valid.d_ge
  have n := pr.valid.n_cases
  have f := pr.form
  have g := pr.bound
  have := pr.width
  unfold Verify.V.total at f
  refine ⟨?_,?_,by omega⟩
  · rw [← w,Spec.Params.forsSigBytes]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos a (by omega))
  · rw [Spec.Params.xmssSigBytes]
    exact Nat.le_trans (by omega : 8≤p.n)
      (Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<p.len+p.hp)) (Nat.le_mul_of_pos_left _ (by omega)))

theorem signatureBound (c : Code v) (pr : Verify.Profile v.s.v p) :
    16000*p.d+4*(InputBytes q p).length≤560000 := by
  have := sizes c pr
  have := pr.valid.d_le
  rw [totalSize c pr];omega

end SignHT
end HarnessX86.Process
