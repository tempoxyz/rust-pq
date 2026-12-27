import HarnessX86.TStep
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

abbrev Acc := Bytes × Bytes × Nat × Nat
def cursorAt (sp i : Nat) (a : Acc) : Args := ⟨sp,i,a.2.2.1,a.2.2.2⟩

def walk (p : Spec.Params) (md sk pk : Bytes) (T L k : Nat) :=
  (List.range k).foldl (fun (st : Acc) j =>
    let (sig, root, tree, leaf) := st
    let adrs := { Spec.Adrs.zero with layer := j, tree := tree }
    let part := Spec.xmssSign p root sk leaf pk adrs
    (sig ++ part, Spec.xmssPkFromSig p leaf part root pk adrs, tree >>> p.hp, tree % 2 ^ p.hp))
    ([],md,T,L)

theorem walkStep (p : Spec.Params) (md sk pk : Bytes) (sp T L k : Nat) :
    walk p md sk pk T L (k+1) =
    let st := walk p md sk pk T L k
    let z := cursorAt sp k st
    (st.1 ++ signed z p st.2.1 sk pk,node z p st.2.1 sk pk,st.2.2.1 >>> p.hp,st.2.2.1 % 2^p.hp) := by
  simp only [walk,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem walkLength (c : Code v) (pr : Verify.Profile v.s.v p) :
    (walk p md sk pk T L k).1.length=k*p.xmssSigBytes := by
  induction k with
  | zero => simp [walk]
  | succ k ih => rw [walkStep p md sk pk 0 T L k];dsimp only;rw [List.length_append,ih,signedSize c pr,Nat.succ_mul]

structure At (v : H) (s : State) (p : Spec.Params) (sp origin k out : Nat) (a : Acc) : Prop where
  input : SignChain.In v.c (cursorAt sp k a) s a.1.length
  tree : a.2.2.1<2^64
  kp : a.2.2.2<2^p.hp
  data : k<p.d → outBytes s.mem (sp+v.msg) v.n=a.2.1
  buf : Owned v sp origin (16000*k) s.mem a.1
  done : 0<k → s.regs v.old=BitVec.ofNat 64 a.1.length ∧ (v.n=32 → s.regs 5=BitVec.ofNat 64 out)

/-- All layers, including the last: the final root is dead, and the
binary skips the last reconstruction. The first projection of the FIPS
fold still gives the exact bytes of ht_sign. -/
theorem Engine.walkAll (c : Engine v) (pr : Verify.Profile v.s.v p)
    (e : Meta v sp out p pk sk s.mem) (budget : origin+16000*p.d+4*(p.d*p.xmssSigBytes) ≤ limit)
    (pc : s.rip=BitVec.ofNat 64 v.c.beginLayer)
    (input : SignChain.In v.c ⟨sp,0,T,L⟩ s 0)
    (ht : T<2^64) (hl : L<2^p.hp) (msg : outBytes s.mem (sp+v.msg) v.n=md)
    (empty : Owned v sp origin 0 s.mem []) (k : Nat) (le : k≤p.d) :
    ReachesRet image (BitVec.ofNat 64 (if k=p.d then v.done else v.c.beginLayer)) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (changes v sp origin) ∧
      At v t p sp origin k out (walk p md sk pk T L k) := by
  induction k with
  | zero =>
    have := pr.valid.d_ge
    rw [ite_eq_right (by omega : 0≠p.d)]
    exact ReachesRet.done pc ⟨rfl,MemFrame.refl _ _,input,ht,hl,fun _=>msg,empty,by omega⟩
  | succ k ih =>
    have part := ih (Nat.le_of_succ_le le)
    rw [ite_eq_right (by omega : k≠p.d)] at part
    refine bind part ?_
    rintro t tp rt ⟨t3,ft,atT⟩
    let st := walk p md sk pk T L k
    let z := cursorAt sp k st
    have live : Live z p := ⟨le,atT.tree,atT.kp⟩
    have et := e.pass c.places ft rt
    have cost := Nat.mul_le_mul_right p.xmssSigBytes le
    rw [Nat.succ_mul] at cost
    have enough : origin+16000*k+16000+4*(st.1.length+p.xmssSigBytes)≤limit := by
      dsimp only [st];rw [walkLength c.toCode pr];omega
    refine (c.step pr live et tp atT.input (atT.data le) atT.buf enough).mono ?_
    rintro u ⟨u3,fu,w,old,ret,vec,data⟩
    rw [walkStep p md sk pk sp T L k]
    rw [← Nat.mul_succ] at vec
    exact ⟨u3.trans t3,ft.trans fu (fun _ _ o=>⟨o,o⟩),w,Nat.lt_of_le_of_lt (Nat.shiftRight_le ..)
      atT.tree,Nat.mod_lt _ (Nat.two_pow_pos _),data,vec,fun _=>⟨old,ret⟩⟩

end SignHT
end HarnessX86.Process
