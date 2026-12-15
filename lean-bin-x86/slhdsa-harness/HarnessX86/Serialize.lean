import HarnessX86.JForest
import HarnessX86.JTree
import HarnessX86.JReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

structure Code (v : J) : Prop extends First v where
  tree : Call v true
  finish : Publish v
  pop : Return v

theorem code_k16 : Code k16 :=
  ⟨⟨layout_k16,init_k16,random_k16,fors_k16,continue_k16⟩,ht_k16,publish_k16,return_k16⟩
theorem code_k24 : Code k24 :=
  ⟨⟨layout_k24,init_k24,random_k24,fors_k24,continue_k24⟩,ht_k24,publish_k24,return_k24⟩
theorem code_k32 : Code k32 :=
  ⟨⟨layout_k32,init_k32,random_k32,fors_k32,continue_k32⟩,ht_k32,publish_k32,return_k32⟩
theorem code_s16 : Code s16 :=
  ⟨⟨layout_s16,init_s16,random_s16,fors_s16,continue_s16⟩,ht_s16,publish_s16,return_s16⟩
theorem code_s24 : Code s24 :=
  ⟨⟨layout_s24,init_s24,random_s24,fors_s24,continue_s24⟩,ht_s24,publish_s24,return_s24⟩
theorem code_s32 : Code s32 :=
  ⟨⟨layout_s32,init_s32,random_s32,fors_s32,continue_s32⟩,ht_s32,publish_s32,return_s32⟩

def signature (v : J) (z : Args) (m : Memory) := firstTwo v z m ++ outBytes m z.hp z.hl

theorem sig_size (v : J) (z : Args) (m : Memory) :
    (signature v z m).length=v.n+z.fl+z.hl := by
  rw [signature,List.length_append,firstTwo_size,out_len]

def produced (m : Memory) (out origin : Nat) (xs : Bytes) :=
  ∃ ptr cap off, Append.Held m out origin 0 ptr cap off xs

/-- Final assembly, moving the vector header to the caller, restoring
the callee-saved registers and returning. The old vectors need not be
adjacent; their bounds are relative to the initial allocation cursor. -/
theorem Code.correct (c : Code v) (e : Env v z origin s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 v.entry) (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (r : live v.pre z s)
    (caller : State) (sl : slots caller s.mem (z.sp+v.save) pushes)
    (ra : s.mem.readLE (z.sp+v.frame-8) 8=ret) (hr : ret<2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+v.frame) ∧ saved caller t ∧
      MemFrame s.mem t.mem (changes v z origin) ∧ produced t.mem z.out origin (signature v z s.mem) := by
  have := c.layout.dim
  have := e.lo
  have h := e.out
  have := e.hi
  have := Append.consts
  unfold J.frame at h
  refine chain (c.toFirst.run e pool pc h4 r) ?_
  rintro t tp ⟨t4,tg,ft,a,b,o,bt⟩
  refine chain (withTree c.layout c.tree c.finish (e.pass c.layout ft) bt (firstTwo_size ..) tp t4 tg) ?_
  rintro u up ⟨u4,fu,bu⟩
  have f := ft.trans fu (rs'' := changes v z origin) (by simp [changes,work];intros;omega)
  rw [(source e c.layout ft).2.2] at bu
  refine (c.pop caller u z.sp ret up u4 (by unfold J.frame;omega) hr
    (by rw [f.accessible];exact e.stack (by omega) (by unfold J.frame;omega))
    (sl.frame f (by simp [changes,work,pushes];omega))
    ((f.readLE _ _ (by simp [changes,work,J.frame];omega)).trans ra)).mono ?_
  rintro w ⟨w4,k,mw⟩
  rw [mw]
  exact ⟨w4,k,f,a,b,o,bu⟩

end Serialize
end HarnessX86.Process
