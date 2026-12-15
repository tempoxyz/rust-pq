import HarnessX86.LClear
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

def keepLen (r : Shape) (z : Args) (m : Memory) :=
  if r.n=16 then m else m.writeLE (z.sp+(if r.n=24 then 32 else 16)) 8 (r.sigLen z)

def Start (r : Shape) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 r.cleared →
    s.regs 4=BitVec.ofNat 64 z.sp → clearRegs r z s → z.hp≤9 → z.tree<2^64 →
    z.layer<2^32 → z.kp<2^32 → z.sp+r.frame+20≤2^47 →
    s.mem.accessible z.sp (r.frame+20) true → s.mem.readLE (z.sp+r.frame+16) 4=z.layer →
    ReachesRet image (BitVec.ofNat 64 r.start) s fun t =>
      loading r z t 0 ∧ t.mem=keepLen r z s.mem

theorem start16 : Start l16 := by
  intro s z pc h4 r hh ht hy hk hi hw hl
  simp [clearRegs,early,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l16,Keys.q16,Portable.b16,Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at pc r hi hw hl ⊢
  obtain ⟨⟨h3,h15,h12,h13,h5⟩,h14⟩ := r
  janus64_run until [0x20aaa0]
  have bk : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
  simp [loading,here,keepLen,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,
    setRegF,setXmmF,h4,h3,h15,h13,h14,
    Nat.mod_eq_of_lt (show z.kp<4294967296 from hk)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)
  rw [← BitVec.ofNat_and,Memops.alignDown _ _ 4 (by omega) (by decide) (by decide) (by decide)]
  congr 1
  omega

theorem start24 : Start l24 := by
  intro s z pc h4 r hh ht hy hk hi hw hl
  simp [clearRegs,early,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l24,Keys.q24,Portable.b24,Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at pc r hi hw hl ⊢
  obtain ⟨⟨h15,h3,h14,h5⟩,h12,h13⟩ := r
  janus64_run until [0x210f40]
  have bk : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
  simp [loading,here,keepLen,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,
    setRegF,h4,h15,h3,h12,
    Nat.mod_eq_of_lt (show z.kp<4294967296 from hk)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)
  rw [Recovery.chunks24 _ hh]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_and,BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.reduceMod]
  rw [Memops.mask8 (((51+z.hp)*16%18446744073709551616)/2) (by omega)]
  rw [Nat.mod_eq_of_lt (show (51+z.hp)*16<18446744073709551616 by omega),
    show (51+z.hp)*16/2/8=51+z.hp by omega,
    Nat.mod_eq_of_lt (show 8*(51+z.hp)*2<18446744073709551616 by omega)]
  omega

theorem start32 : Start l32 := by
  intro s z pc h4 r hh ht hy hk hi hw hl
  simp [clearRegs,early,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,l32,Keys.q32,Portable.b32,Nat.reduceAdd,Nat.reduceMul,Nat.add_assoc] at pc r hi hw hl ⊢
  obtain ⟨⟨h14,h15,h13,h3,h5⟩,h12⟩ := r
  janus64_run until [0x2176f0]
  have bk : revBytesNat 4 z.kp<4294967296 := rev_bound _ _
  simp [loading,here,keepLen,Shape.n,Shape.l,Shape.sigLen,Shape.buf,Keys.Variant.l,Keys.Variant.n,
    setRegF,h4,h14,h15,h12,
    Nat.mod_eq_of_lt (show z.kp<4294967296 from hk)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)
  rw [← BitVec.ofNat_and,Memops.alignDown _ _ 5 (by omega) (by decide) (by decide) (by decide)]
  congr 1
  omega


end Sha.Recover
end HarnessX86.Process
