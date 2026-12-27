import HarnessX86.MEnv
import HarnessX86.MBegin
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

theorem changed (mt : m1=header w sp ptr cap len m) :
    MemFrame m m1 [(sp+w.q.d,sp+w.q.d+24)] := by
  rw [mt];unfold header
  repeat apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

theorem relocate (lo : bssEnd+4096 ≤ z.sp) (v : SignChain.Buffer w.c z.sp m origin ptr cap off xs)
    (mt : m1=header w z.sp ptr cap xs.length m) :
    Held w z m1 origin ptr cap off xs := by
  have f := changed mt
  have b := v.vec
  have := b.fits
  have := b.addr
  have := v.size
  have : limit < 2^47 := by decide
  have := Append.consts
  have po := v.pool.pass f (by simp;omega) (by simp;omega)
  refine ⟨⟨?_,?_,?_,?_,b.fits,b.addr,b.prior⟩,po,v.start,v.first,v.space,v.cost⟩
  · rw [mt,header,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self];omega
  · rw [mt,header,readLE_writeLE_self];omega
  · rw [mt,header,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self];omega
  · by_cases hp : 0<cap
    · have := b.right v.pool hp
      exact (bytes_frame f _ _ (by simp;omega)).trans b.value
    · rw [List.eq_nil_of_length_eq_zero (by omega : xs.length=0)];rfl

def At (w : M) (z : Args) (s : State) (origin j : Nat) (xs : Bytes) :=
  Regs w z s j xs.length ∧ ∃ ptr cap off, Held w z s.mem origin ptr cap off xs

theorem fromWots (start : Begin w) (e : Env w z s.mem hp pk sk)
    (pc : s.rip=BitVec.ofNat 64 w.c.outer)
    (b : SignChain.At w.c z s origin w.c.wlen xs) :
    ReachesRet image (BitVec.ofNat 64 w.head) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (area w z.sp origin) ∧ At w z t origin 0 xs := by
  obtain ⟨⟨h4,ha,ht,_⟩,_,pt,ct,o,v,_⟩ := b
  have hg := e.height
  refine (start s z pt ct xs.length hp pc ⟨h4,ha,ht⟩ hg.1 hg.2 e.space.hi
    (e.space.wr (by omega) (by omega)) v.vec.head v.vec.pointer v.vec.len
    (Verify.lowWord e.book.hg (by omega))).mono ?_
  rintro t ⟨r,k,mt⟩
  exact ⟨k,(changed mt).mono (by simp [area,childArea] <;> intros <;> omega),r,
    pt,ct,o,relocate e.space.lo v mt⟩

theorem point_length (fam : p.family=.shake) : (point z p pk sk j).length=p.n := by
  unfold point
  cases j <;> simp only [Spec.xmssNode,Spec.wotsPkGen,Spec.T,Spec.H,fam,Spec.shake256_length]

theorem blockSize (pr : SignChain.Params w.c p) :
    (block z p md sk pk j).length = (w.c.wlen+j)*w.n := by
  induction j with
  | zero => simp [block,auth,SignChain.signatureSize pr,M.n]
  | succ j ih =>
    rw [blockStep,List.length_append,ih,point_length pr.fam,pr.width,← Nat.add_assoc,Nat.succ_mul]

theorem blockEq :
    block z p md sk pk p.hp = Spec.xmssSign p md sk z.kp pk (ad z) := rfl

end SignTree
end HarnessX86.Process
