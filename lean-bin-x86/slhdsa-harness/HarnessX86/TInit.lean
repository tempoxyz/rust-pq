import HarnessX86.TBegin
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

def extra (v : H) (sp : Nat) :=
  if v.n=32 then [(sp+v.c.leaf,sp+v.c.leaf+8),(sp+v.cache,sp+v.cache+8)]
  else [(sp+v.fs,sp+v.fs+8)]
def setupArea (v : H) (sp : Nat) :=
  (sp+v.vec,sp+v.vec+24) :: (sp+v.msg,sp+v.msg+v.n) :: (sp+v.depth,sp+v.depth+4) :: extra v sp

structure Init (v : H) : Prop where
  enter : Begin v
  gap : v.s.root+v.n≤v.vec ∨ v.vec+24≤v.s.root
  keep : ∀ sp, Outside (sp+v.vec) 24 ((sp+v.msg,sp+v.msg+v.n) :: (sp+v.depth,sp+v.depth+4) :: extra v sp) ∧
    Outside (sp+v.msg) v.n ((sp+v.depth,sp+v.depth+4) :: extra v sp) ∧
    Outside (sp+v.depth) 4 (extra v sp) ∧
    (v.n=32 → Outside (sp+v.fs) 8 (setupArea v sp))
  before : ∀ sp, Outside (sp+v.s.hp) 8 (setupArea v sp) ∧
    Outside (sp+v.s.shift) 8 (setupArea v sp) ∧ Outside (sp+v.mask) 8 (setupArea v sp) ∧
    Outside (sp+v.s.out) 8 (setupArea v sp) ∧ Outside (sp+v.s.r) v.n (setupArea v sp) ∧
    Outside (sp+v.s.pk) v.n (setupArea v sp) ∧ Outside (sp+v.s.sk) v.n (setupArea v sp)
  saved : v.n=32 → v.s.fptr=v.fs
  top : v.fs+8≤v.s.save ∧ v.c.leaf+8≤v.s.save

macro "ht_places " b:term : tactic => `(tactic| (
  refine ⟨$b,by decide,?_,?_,by decide,by decide⟩ <;> intro sp <;>
    simp [setupArea,extra,H.c,H.s,H.mask,H.msg,SignChain.C.msg] <;> omega))

theorem init16 : Init h16 := by ht_places begin16
theorem init24 : Init h24 := by ht_places begin24
theorem init32 : Init h32 := by ht_places begin32

theorem headerFacts (v : H) (m : Memory) (sp : Nat) :
    let b := header v m sp
    MemFrame m b [(sp+v.vec,sp+v.vec+24)] ∧ b.readLE (sp+v.vec) 8=0 ∧
    b.readLE (sp+v.vec+8) 8=1 ∧ b.readLE (sp+v.vec+16) 8=0 := by
  simp only [header]
  refine ⟨?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals decide

theorem Init.facts (c : Init v) (eq : m1=fill v m sp d ptr L)
    (lo : bssEnd+4096≤sp) (small : d≤22) (po : Pool m off) (pt : ptr<2^47)
    (savedPtr : v.n=32 → m.readLE (sp+v.fs) 8=ptr) :
    MemFrame m m1 (setupArea v sp) ∧ Owned v sp off 0 m1 [] ∧
    m1.readLE (sp+v.depth) 4=d ∧ m1.readLE (sp+v.fs) 8=ptr ∧
    outBytes m1 (sp+v.msg) v.n=outBytes m (sp+v.s.root) v.n := by
  let b := header v m sp
  let a := copyMem b (sp+v.msg) (sp+v.s.root) v.n
  let q := a.writeLE (sp+v.depth) 4 d
  have := Append.consts
  have fx : MemFrame q m1 (extra v sp) := by
    rw [eq,fill,extra]
    split
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    · exact memFrame_writeLE' ..
  obtain ⟨f0,ch,ph,lh⟩ := headerFacts v m sp
  have fh : MemFrame m b [(sp+v.vec,sp+v.vec+24)] := f0
  have fa : MemFrame b a [(sp+v.msg,sp+v.msg+v.n)] := copy_frame ..
  have fq : MemFrame a q [(sp+v.depth,sp+v.depth+4)] := memFrame_writeLE' ..
  have ff := fq.trans fx (rs'' := (sp+v.depth,sp+v.depth+4)::extra v sp)
    (by rintro x n ⟨a,b⟩;exact ⟨⟨a,trivial⟩,b⟩)
  have ft := fa.trans ff (rs'' := (sp+v.msg,sp+v.msg+v.n)::(sp+v.depth,sp+v.depth+4)::extra v sp)
    (by rintro x n ⟨a,b⟩;exact ⟨⟨a,trivial⟩,b⟩)
  have frame := fh.trans ft (rs'' := setupArea v sp) (by rintro x n ⟨a,b⟩;exact ⟨⟨a,trivial⟩,b⟩)
  have pool := po.pass frame (by simp [setupArea,extra];split <;> simp <;> omega)
    (by simp [setupArea,extra];split <;> simp <;> omega)
  obtain ⟨vec,msg,dep,ready⟩ := c.keep sp
  refine ⟨frame,⟨1,0,off,Append.Held.empty pool ?_ ?_ ?_,?_⟩,?_,?_,?_⟩
  · exact (ft.readLE _ _ (vec.of_sub (by omega) (by omega))).trans ch
  · exact (ft.readLE _ _ (vec.of_sub (by omega) (by omega))).trans ph
  · exact (ft.readLE _ _ (vec.of_sub (by omega) (by omega))).trans lh
  · intro e;rw [eq,fill,ite_eq_left e,readLE_writeLE_self]
  · rw [fx.readLE _ _ dep];unfold q;rw [readLE_writeLE_self];omega
  · by_cases h : v.n=32
    · exact (frame.readLE _ _ (ready h)).trans (savedPtr h)
    · rw [eq,fill,ite_eq_right h,readLE_writeLE_self];omega
  · rw [bytes_frame ff _ _ msg]
    have := c.gap
    exact (copy_out ..).trans (bytes_frame fh _ _ (by simp;omega))

end SignHT
end HarnessX86.Process
