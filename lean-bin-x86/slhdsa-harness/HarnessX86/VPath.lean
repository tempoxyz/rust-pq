import HarnessX86.VStep
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

/-- Exactly the prefix of the fold in Algorithm 13, including the next
tree and leaf held in registers by the implementation. -/
def walk (p : Spec.Params) (msg sig pk : Bytes) (T L k : Nat) :=
  (List.range k).foldl (fun (st : Bytes × Nat × Nat) j =>
    let (node, tree, leaf) := st
    let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
    let xs := (sig.drop (j * p.xmssSigBytes)).take p.xmssSigBytes
    (Spec.xmssPkFromSig p leaf xs node pk adrs, tree >>> p.hp, tree % 2 ^ p.hp))
    (msg, T, L)

theorem walk_next (p : Spec.Params) (msg sig pk : Bytes) (T L k : Nat) :
    walk p msg sig pk T L (k+1) =
    let st := walk p msg sig pk T L k
    (Spec.xmssPkFromSig p st.2.2 ((sig.drop (k*p.xmssSigBytes)).take p.xmssSigBytes)
      st.1 pk {Spec.Adrs.zero with layer := k, tree := st.2.1},st.2.1 >>> p.hp,st.2.1 % 2^p.hp) := by
  simp only [walk,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem walk_eq (p : Spec.Params) (msg sig pk root : Bytes) (T L : Nat) :
    ((walk p msg sig pk T L p.d).1 == root) = Spec.htVerify p msg sig pk T L root := by
  simp only [Spec.htVerify,walk]

structure AtLayer (v : V) (p : Spec.Params) (s : State) (sp k : Nat) (st : Bytes × Nat × Nat) : Prop where
  regs : live v s sp (v.ht p) p.xmssSigBytes k (k*p.xmssSigBytes) st.2.1 st.2.2
  node : outBytes s.mem (sp+v.node) v.n = st.1
  tree : st.2.1 < 2^64
  leaf : st.2.2 < 2^32

theorem block_eq (e : Area v sp m) (pr : Profile v p) (g : Layout v)
    (f : MemFrame m m1 (paths v sp)) (le : x+p.xmssSigBytes ≤ v.total p) :
    v.block p m1 x = ((outBytes m (v.ht p) (v.total p)).drop x).take p.xmssSigBytes ∧
    outBytes m1 seed v.n = outBytes m seed v.n := by
  obtain ⟨b,h,_,i,j⟩ := pr.fits g
  have := e.lo
  have := bot.2.2.1
  refine ⟨?_,bytes_frame f _ _ (by simp [paths];omega)⟩
  rw [V.block,bytes_frame f _ _ (by simp [paths];omega),← out_drop _ _ _ _ (by omega),
    ← out_take _ _ _ _ (by omega)]

theorem Route.walkAll (c : Route v) (pr : Profile v p) (e : Area v sp s.mem)
    (r : Static v sp p s.mem) (pool : Pool s.mem off) (budget : off+3072*p.d ≤ limit)
    (pc : s.rip = BitVec.ofNat 64 v.loop) (w : AtLayer v p s sp 0 (msg,T,L)) (k : Nat) (bound : k ≤ p.d) :
    ReachesRet image (BitVec.ofNat 64 (if k=p.d then v.test else v.loop)) s fun t =>
      AtLayer v p t sp k (walk p msg (outBytes s.mem (v.ht p) (v.total p)) (outBytes s.mem seed v.n) T L k) ∧
      MemFrame s.mem t.mem (paths v sp) ∧ (∃ last, off ≤ last ∧ last ≤ off+3072*k ∧ Pool t.mem last) := by
  have d := pr.valid.d_ge
  induction k with
  | zero =>
    rw [ite_eq_right (by omega : 0≠p.d)]
    exact ReachesRet.done pc ⟨w,MemFrame.refl _ _,off,by omega,by omega,pool⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨a,ft,⟨o,lb,ub,pt⟩⟩
    rw [ite_eq_right (by omega : k≠p.d)] at tp
    have enough := Nat.mul_le_mul_right p.xmssSigBytes bound
    rw [Nat.succ_mul] at enough
    refine (c.step pr (e.paths ft rt) (r.pass c.sep e.lo ft) pt (by omega) tp a.regs bound a.tree a.leaf enough).mono ?_
    rintro u ⟨hu,fu,⟨x,b,h,pu⟩,out⟩
    have hp := Nat.pow_le_pow_right (by decide : 0<2) pr.valid.hp_le
    obtain ⟨part,seedEq⟩ := block_eq e pr c.layout ft enough
    rw [walk_next]
    refine ⟨⟨?_,?_,Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.tree,?_⟩,
      ft.trans fu (fun _ _ r => ⟨r,r⟩),x,by omega,by omega,pu⟩
    · rw [Nat.succ_mul];exact hu
    · rw [out,V.parent,a.node,part,seedEq]
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos p.hp)) (by omega)

end Verify
end HarnessX86.Process
