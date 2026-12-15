import HarnessX86.OBind32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

def Latch (pad : Bool) := ∀ (s : State) (sp a len off : Nat) (v : List Word) (z : W32.Vector),
    s.rip=BitVec.ofNat 64 (body pad).done → s.regs 4=BitVec.ofNat 64 sp →
    sp+360≤2^47 → s.mem.accessible sp 360 true →
    W32.inRegs (body pad) s z → mirrors (body pad) s → hold pad s v →
    stashed pad s.mem sp off v → fixed pad s.mem sp a len → off+64≤len → len<2^32 →
    ReachesRet image (BitVec.ofNat 64 (testPC pad off len)) s fun t =>
      regs pad t sp a len (off+64) (W32.feed v z) ∧ MemFrame s.mem t.mem (area sp)

theorem latch0 : Latch false := by
  intro s sp a len off v z pc h4 hi hw r mir k b q ok sz
  rcases z with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  simp only [body,Bool.false_eq_true,ite_false,rd20b8d0,W32.inRegs] at r pc
  obtain ⟨r13,r2,r15,r8,r14,r6,r12,r3⟩ := r
  have r5 := (mir 5 2 (by decide)).trans r2
  have r9 := (mir 9 6 (by decide)).trans r6
  obtain ⟨r10,r11⟩ := k
  obtain ⟨⟨_,u32,u72,u84,u16,u8,_,u24,u48⟩,_⟩ := b
  obtain ⟨u64,u40⟩ := q
  change s.mem.readLE (sp+40) 8=len at u40
  have raw : ReachesRet image (BitVec.ofNat 64 (if off+128≤len then 0x20b890 else 0x20b9b4)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=BitVec.ofNat 64 (off+64) ∧
      Live t (W32.feed v (w0,w1,w2,w3,w4,w5,w6,w7)) ∧ t.regs 2=BitVec.ofNat 64 len ∧
      t.regs 0=BitVec.ofNat 64 (off+64+64) ∧ aux t (W32.feed v (w0,w1,w2,w3,w4,w5,w6,w7)) ∧
      t.mem=shadow s.mem sp (W32.feed v (w0,w1,w2,w3,w4,w5,w6,w7)) := by
    janus64_run until [0x20b890,0x20b9b4]
    all_goals
      split <;> first | (apply ReachesRet.done rfl) | bv_omega
      simp [setRegF,Live,aux,shadow,W32.feed,Seed.trim32,BitVec.add_comm,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.ofNat_add,h4] <;> bv_omega
  refine raw.mono ?_
  rintro t ⟨t4,t1,l,t2,t0,at',mt⟩
  obtain ⟨f,e⟩ := shadow_ok s.mem sp (W32.feed v (w0,w1,w2,w3,w4,w5,w6,w7))
  rw [← mt] at f e
  exact ⟨⟨t4,t1,l,⟨(f.readLE _ _ (by simp [small])).trans u64,
    (f.readLE _ _ (by simp [small])).trans u40⟩,t2,t0,at',e⟩,
    f.mono (by simp [area,small];intros;omega)⟩

theorem latch1 : Latch true := by
  intro s sp a len off v z pc h4 hi hw r mir k b q ok sz
  rcases z with ⟨w0,w1,w2,w3,w4,w5,w6,w7⟩
  simp only [body,ite_true,rd20bae0,W32.inRegs] at r pc
  obtain ⟨r8,r6,r15,r3,r9,r2,r1,r0⟩ := r
  have r10 := (mir 10 6 (by decide)).trans r6
  have r12 := (mir 12 2 (by decide)).trans r2
  obtain ⟨r5,r13,r14⟩ := k
  obtain ⟨u48,u32,u24⟩ := b.2 rfl
  obtain ⟨u12,u56,u8⟩ := b.1
  have u16 : s.mem.readLE (sp+16) 8=len := q.2
  change ReachesRet image (BitVec.ofNat 64 (if off+65≤len then 0x20ba80 else 0x20bbb8)) s _
  janus64_run until [0x20ba80,0x20bbb8]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨⟨h4,?_,?_,q,?_⟩,MemFrame.refl _ _⟩
    · simp [setRegF]
    · simp [Live,W32.feed,setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64)]
    · simp [setRegF]

theorem latch (pad : Bool) : Latch pad := by cases pad;exact latch0;exact latch1


end Sha.Stream.S32
end HarnessX86.Process
