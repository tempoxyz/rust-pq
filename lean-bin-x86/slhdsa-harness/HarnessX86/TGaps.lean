import HarnessX86.TConfig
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

def core (v : H) (sp : Nat) (rs : List (Nat × Nat)) :=
  Outside (sp+v.s.hp) 8 rs ∧ Outside (sp+v.depth) 4 rs ∧
  Outside (sp+v.s.shift) 8 rs ∧ Outside (sp+v.mask) 8 rs ∧ Outside (sp+v.s.out) 8 rs ∧
  Outside (sp+v.s.pk) v.n rs ∧ Outside (sp+v.s.sk) v.n rs

def protectedFields (v : H) (sp origin : Nat) :=
  let rs := changes v sp origin
  core v sp rs ∧ Outside (sp+v.fs) 8 rs ∧ Outside (sp+v.s.r) v.n rs

structure Places (v : H) : Prop where
  whole : ∀ sp origin, bssEnd+4096≤sp → protectedFields v sp origin
  recovery : ∀ sp origin, bssEnd+4096≤sp →
    Outside (sp+v.vec) 24 (recoveryArea v sp origin) ∧
    Outside (sp+v.cache) 8 (recoveryArea v sp origin) ∧
    Outside (sp+v.c.amount) 8 (recoveryArea v sp origin)
  leaf : ∀ sp, Outside (sp+v.vec) 24 [(sp+v.c.leaf,sp+v.c.leaf+8)] ∧
    Outside (sp+v.cache) 8 [(sp+v.c.leaf,sp+v.c.leaf+8)]
  root : ∀ sp origin, bssEnd+4096≤sp → Outside (sp+v.msg) v.n (growArea v sp origin) ∧
    Outside (sp+v.msg) v.n [(sp+v.c.leaf,sp+v.c.leaf+8)]
  scratch : v.msg+v.n≤v.raw ∨ v.raw+v.n≤v.msg
  size : v.s.pk+v.n≤v.s.save ∧ 8≤v.n ∧ v.n≤32
  heap : v.w.c.wlen*v.n≤2144
  span : ∀ sp origin a n, (a+n≤sp-4096 ∨ sp+v.s.save≤a) →
    (a+n≤Arena.base+origin ∨ cursor+8≤a) → Outside a n (changes v sp origin)

macro "ht_gaps" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  refine ⟨?_,?_,?_,?_,by decide,by decide,by decide,?_⟩
  · intro sp origin lo
    simp [protectedFields,core,changes,SignTree.changes,SignChain.changes,SignChain.allRows,SignChain.area,SignChain.one,SignChain.work,SignChain.scratch,SignChain.ab,SignChain.C.amount,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg] <;> omega
  · intro sp origin lo
    simp [recoveryArea,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,SignChain.C.amount] <;> omega
  · intro sp; simp [H.c] <;> omega
  · intro sp origin lo; simp [growArea,H.c,H.msg,SignChain.C.msg] <;> omega
  · intro sp origin a n stk heap
    simp [H.s,H.c] at stk
    simp [changes,SignTree.changes,SignChain.changes,SignChain.allRows,SignChain.area,SignChain.one,SignChain.work,SignChain.scratch,SignChain.ab,SignChain.C.amount,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg] <;> omega))

theorem places16 : Places h16 := by ht_gaps
theorem places24 : Places h24 := by ht_gaps
theorem places32 : Places h32 := by ht_gaps

def H.args (v : H) (z : Args) (ptr hp : Nat) : Recovery.Args :=
  ⟨z.sp-32-v.r.frame,z.sp+v.raw,z.sp+v.s.pk,ptr,hp,z.kp,z.layer,z.tree⟩

structure Code (v : H) : Prop where
  layout : Layout v
  places : Places v
  signer : SignTree.Signer v.w
  recover : Recovery.Code v.r
  dims : Verify.Layout v.s.v

theorem code16 : Code h16 :=
  ⟨layout16,places16,SignTree.signer16,Recovery.code16,Verify.layout16⟩
theorem code24 : Code h24 :=
  ⟨layout24,places24,SignTree.signer24,Recovery.code24,Verify.layout24⟩
theorem code32 : Code h32 :=
  ⟨layout32,places32,SignTree.signer32,Recovery.code32,Verify.layout32⟩

theorem Code.width (c : Code v) (pr : Verify.Profile v.s.v p) : p.n=v.n :=
  (pr.width.trans c.signer.wots.body.layout.main.width.1).trans c.layout.width.2.2.symm

theorem Code.params (c : Code v) (pr : Verify.Profile v.s.v p) : SignChain.Params v.w.c p :=
  ⟨pr.family,(c.width pr).trans c.layout.width.1.symm,pr.valid.lgw_eq,pr.lg.1,pr.lg.2⟩

theorem Code.sigSize (c : Code v) (pr : Verify.Profile v.s.v p) :
    8≤p.xmssSigBytes ∧ p.xmssSigBytes≤2432 := by
  refine ⟨?_,(SignTree.size c.signer.toCode (c.params pr) pr.valid.hp_le).2⟩
  have := c.places.size
  have := pr.valid.hp_pos
  rw [Spec.Params.xmssSigBytes,c.width pr]
  exact Nat.le_trans (by omega : 8≤v.n) (Nat.le_mul_of_pos_left _ (by omega))

theorem Code.room (c : Code v) : 640 ≤ v.s.save := c.signer.wots.body.layout.main.size.1

theorem inc : (next z hp).sp=z.sp := rfl

end SignHT
end HarnessX86.Process
