import HarnessX86.LSaved
import HarnessX86.UThash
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

def addressMem (m : Memory) (d : Nat) (z : Args) :=
  let r := m.writeLE (d+8) 4 z.layer
  let r := r.writeLE d 8 z.tree
  let r := r.writeLE (d+12) 4 1
  let r := r.writeLE (d+16) 4 z.kp
  r.writeLE (d+20) 8 0

theorem addrFacts (m : Memory) (d : Nat) (z : Args) (ly : z.layer<2^32) (tr : z.tree<2^64)
    (kp : z.kp<2^32) :
    MemFrame m (addressMem m d z) [(d,d+28)] ∧
    adrs (addressMem m d z) d=Spec.wotsPkAdrs z.address := by
  unfold addressMem
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp only [adrs,Spec.wotsPkAdrs,Spec.Adrs.setTypeAndClear,Spec.WOTS_PK,Args.address]
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self]
  simp (disch := omega) only [Janus.Arm64.Memory.readLE_writeLE_inside,Nat.zero_div,Nat.zero_mod]
  rw [Nat.mod_eq_of_lt (show z.layer<256^4 from ly),Nat.mod_eq_of_lt (show z.tree<256^8 from tr),
    Nat.mod_eq_of_lt (show z.kp<256^4 from kp)]
  try rfl

def hashArgs (r : Shape) (z : Args) : Keys.Args :=
  ⟨z.sp,z.sp+r.node,z.sp+r.buf,z.seed,z.sp+r.adr⟩

def Jump (r : Shape) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 r.after → s.regs 4=BitVec.ofNat 64 z.sp → toHash r z s →
    z.layer<2^32 → z.kp<2^32 → 8≤z.sp → z.sp+r.frame+20≤2^47 →
    s.mem.accessible (z.sp-8) (8+r.frame+20) true → s.mem.readLE (z.sp+r.frame+8) 8=z.tree →
    ReachesRet image (BitVec.ofNat 64 r.q.thash) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ Thash.argRegs (hashArgs r z) t ∧
      held r z t ∧ t.mem=(addressMem s.mem (z.sp+r.adr) z).writeLE (z.sp-8) 8 r.climb

theorem jump16 : Jump l16 := by
  intro s z pc h4 r ly kp lo hi hw tr
  simp only [l16,Keys.q16,toHash,held,Shape.buf,Nat.reduceAdd,Nat.add_assoc] at pc r hi hw tr ⊢
  obtain ⟨⟨h3,h15,v⟩,h5,h12,h14⟩ := r
  janus64_run until [0x20ac70]
  simp [Thash.argRegs,hashArgs,addressMem,Shape.buf,setRegF,Nat.add_assoc,
    Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show z.kp<4294967296 from kp)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem jump24 : Jump l24 := by
  intro s z pc h4 r ly kp lo hi hw tr
  simp only [l24,Keys.q24,toHash,held,Shape.buf,Nat.reduceAdd,Nat.add_assoc] at pc r hi hw tr ⊢
  obtain ⟨⟨h15,h3,v⟩,h5,h14,h13⟩ := r
  janus64_run until [0x211240]
  simp [Thash.argRegs,hashArgs,addressMem,Shape.buf,setRegF,Nat.add_assoc,
    Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show z.kp<4294967296 from kp)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem jump32 : Jump l32 := by
  intro s z pc h4 r ly kp lo hi hw tr
  simp only [l32,Keys.q32,toHash,held,Shape.buf,Nat.reduceAdd,Nat.add_assoc] at pc r hi hw tr ⊢
  obtain ⟨⟨h14,h15,v⟩,h5,h13,h12⟩ := r
  janus64_run until [0x217a70]
  simp [Thash.argRegs,hashArgs,addressMem,Shape.buf,setRegF,Nat.add_assoc,
    Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show z.kp<4294967296 from kp)]
  all_goals repeat' first | assumption | constructor | (bv_omega;done)

theorem jump (h : Real r) : Jump r := by
  rcases h with rfl|rfl|rfl
  · exact jump16
  · exact jump24
  · exact jump32

end Sha.Recover
end HarnessX86.Process
