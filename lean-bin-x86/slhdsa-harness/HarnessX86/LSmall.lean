import HarnessX86.LChoose
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}
variable {j0 idx h : Nat}

theorem step16 : Step l16 := by
  intro p pk s z i idx hp e pc r _ hi jb
  have lo := e.lo
  have hs : z.sp+4468≤2^47 := e.hi
  have top : 0x227db0≤bssEnd := by decide
  have nc : z.seed+112≤z.sp-3880 ∨ z.sp+4468≤z.seed := e.seedAway
  have hn : l16.n=16 := rfl
  obtain ⟨sb,ne,rd⟩ := slice e hi
  rw [hn] at sb ne rd
  change sibling l16 z i+16≤z.sp-3880 ∨ z.sp+4468≤sibling l16 z i at ne
  refine chain (choose16 s z i idx pc r hi e.height.2 jb (by omega) hs e.layer
    (e.wr (by omega) (by change _≤z.sp+4468;omega)) e.ctx e.tr e.ly) ?_
  rintro t tp ⟨t4,regs,keep,mt⟩
  let x := {s with mem:=tree16 s.mem z i idx}
  let y := child16 z i idx
  obtain ⟨f,ad⟩ := tree16_ok e hi jb
  have fx : MemFrame s.mem x.mem [(z.sp+104,z.sp+132)] := f
  have c := e.cached.pass fx (by rw [hn];simp;omega)
  have ra : x.mem.accessible (sibling l16 z i) 16 false := (fx.accessible _ _ _).trans rd
  have wr : ∀ {a k}, z.sp-360≤a → a+k≤z.sp+132 → x.mem.accessible a k true :=
    fun lb ub => (fx.accessible _ _ _).trans (e.wr (by omega) (by change _≤z.sp+4468;omega))
  have rb : x.mem.accessible (z.sp+16) 16 false := accessible_read_of_write _ (wr (by omega) (by omega))
  have room : SmallPair.Room y x.mem := by
    refine ⟨?_,?_,?_,e.seedTop,?_,?_,?_,?_,?_,?_,?_,?_,wr ?_ ?_,wr ?_ ?_,
      (fx.accessible _ _ _).trans e.seedRd,accessible_read_of_write _ (wr ?_ ?_),?_,?_,
      e.const.pass fx (by simp;omega)⟩ <;> dsimp only [y,child16] <;>
      first | omega | (split <;> first | exact ra | exact rb | omega)
  have eq : z.sp-360+352=z.sp-8 := by omega
  refine (SmallPair.call hp.family (show p.n=16 from hp.n) x t y room tp
    (by change _=BitVec.ofNat 64 (z.sp-360+352);rw [eq,t4]) regs c (ret:=l16.latch)
    (by decide) (by change _=x.mem.writeLE (z.sp-360+352) 8 l16.latch;rw [eq];exact mt)).mono ?_
  rintro u ⟨u4,gu,fu,out⟩
  change u.regs 4=BitVec.ofNat 64 (z.sp-360+360) at u4
  rw [Nat.sub_add_cancel (by omega)] at u4
  refine ⟨u4,pending.pass (Or.inl rfl) keep gu,fx.trans fu ?_,?_⟩
  · simp [y,child16,trail,Shape.buf,Shape.wide,Shape.n,l16,Keys.q16,Keys.Variant.n,Portable.b16];intros;omega
  have eqA : adrs x.mem (z.sp+104)=parent z i (idx/2) := ad
  have n : outBytes x.mem (z.sp+16) 16=node l16 z.sp s := bytes_frame fx _ _ (by simp)
  have a : outBytes x.mem (sibling l16 z i) 16=other l16 z s.mem i :=
    bytes_frame fx _ _ (by simp;omega)
  dsimp only [y,child16] at out
  rw [eqA] at out
  unfold combined pair
  split <;> rename_i h
  · rw [ite_eq_left h,ite_eq_left h,n,a] at out
    exact out
  · rw [ite_eq_right h,ite_eq_right h,n,a] at out
    exact out

end Sha.Recover
end HarnessX86.Process
