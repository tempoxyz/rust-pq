import HarnessX86.UWEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Plus
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys Thash
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def setPK (m : Memory) (sp a : Nat) :=
  let r := m.writeLE (sp+16) 4 (m.readLE (a+8) 4)
  let r := r.writeLE (sp+8) 8 (m.readLE a 8)
  let r := r.writeLE (sp+20) 4 1
  let r := r.writeLE (sp+24) 4 (m.readLE (a+16) 4)
  r.writeLE (sp+28) 8 0

theorem setPK_ok (m : Memory) (sp a : Nat) :
    MemFrame m (setPK m sp a) [(sp+8,sp+36)] ∧
    adrs (setPK m sp a) (sp+8)=Spec.wotsPkAdrs (adrs m a) := by
  unfold setPK
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp only [adrs,Spec.wotsPkAdrs,Spec.Adrs.setTypeAndClear,Spec.WOTS_PK,Nat.add_assoc,Nat.reduceAdd]
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self]
  simp (disch := omega) only [Janus.Arm64.Memory.readLE_writeLE_inside,Nat.zero_div,Nat.zero_mod]
  have h1 : m.readLE (a+8) 4<256^4 := readLE_lt _ _ _
  have h2 : m.readLE a 8<256^8 := readLE_lt _ _ _
  have h3 : m.readLE (a+16) 4<256^4 := readLE_lt _ _ _
  rw [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,Nat.mod_eq_of_lt h3]
  try rfl

def ToHash (w : Format) :=
  ∀ (s t : State) (z : Args), t.rip=BitVec.ofNat 64 (w.q.wots+93) →
    t.regs 4=BitVec.ofNat 64 z.sp → savedArgs z s t → 8≤z.sp → z.sp+40≤2^47 →
    z.addr+28≤2^47 → t.mem.accessible z.addr 28 false → t.mem.accessible (z.sp-8) 48 true →
    ReachesRet image (BitVec.ofNat 64 w.q.thash) t fun u =>
      u.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ Thash.argRegs (hashArgs z) u ∧
      u.regs 5=s.regs 5 ∧ u.regs 13=s.regs 13 ∧
      u.mem=(setPK t.mem z.sp z.addr).writeLE (z.sp-8) 8 (w.q.wots+156)

def Return (w : Format) :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 (w.q.wots+156) →
    t.regs 4=BitVec.ofNat 64 sp → sp+4368≤2^47 → ret<2^47 →
    t.regs 5=s.regs 5 → t.regs 13=s.regs 13 → t.mem.accessible (sp+4328) 40 true →
    slots s t.mem (sp+4328) pushed → t.mem.readLE (sp+4360) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+4368) ∧ saved s u ∧ u.mem=t.mem

macro "wpk_hash " u:term " keys " q:term " toPC " k:term : tactic => `(tactic| (
  intro s t z pc h4 r lo hi ha hr hw
  obtain ⟨r3,r12,r14,r15,r5,r13⟩ := r
  simp [$u:term,$q:term] at pc ⊢
  janus64_run until [$k:term]
  simp [Thash.argRegs,hashArgs,setRegF,r3,r12,r14,r15,r5,r13,setPK,trim_4]
  all_goals repeat' first | constructor | bv_omega | rfl))

macro "wpk_ret " u:term " keys " q:term : tactic => `(tactic| (
  intro s t sp ret pc h4 hi hr r5 r13 hw sl ra
  have g3 := sl 0 3 rfl
  have g12 := sl 1 12 rfl
  have g14 := sl 2 14 rfl
  have g15 := sl 3 15 rfl
  simp [Nat.add_assoc,$u:term,$q:term] at pc g3 g12 g14 g15
  janus64_run
  all_goals simp [saved,setRegF,r5,r13] <;> bv_omega))

theorem hash16 : ToHash u16 := by wpk_hash u16 keys q16 toPC 0x20ac70
theorem ret16 : Return u16 := by wpk_ret u16 keys q16

theorem hash24 : ToHash u24 := by wpk_hash u24 keys q24 toPC 0x211240
theorem ret24 : Return u24 := by wpk_ret u24 keys q24

theorem hash32 : ToHash u32 := by wpk_hash u32 keys q32 toPC 0x217a70
theorem ret32 : Return u32 := by wpk_ret u32 keys q32

theorem sites (h : Real w) : Enter w ∧ Again w ∧ ToHash w ∧ Return w ∧ w.q.wots+156<2^47 := by
  rcases h with rfl|rfl|rfl
  · exact ⟨enter16,again16,hash16,ret16,by decide⟩
  · exact ⟨enter24,again24,hash24,ret24,by decide⟩
  · exact ⟨enter32,again32,hash32,ret32,by decide⟩

end Sha.Plus
end HarnessX86.Process
