import HarnessX86.UNarrow
import HarnessX86.UAddress
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA256 (Word schedule compress blockAt)
open Digest.D32 (run)
variable {v : List Word} {o target : Nat}

theorem trim (v : Word) : v.toNat%256^4=v.toNat := Nat.mod_eq_of_lt v.isLt

theorem scratch1_ok (m : Memory) (sp i : Nat) (v : List Word) (hi : i<10) :
    MemFrame m (scratch1 m sp i v) [(sp+8,sp+16),(sp+48,sp+56)] ∧
    Waiting (scratch1 m sp i v) sp i v := by
  unfold scratch1 Waiting
  constructor
  · iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,trim,
    Nat.mod_eq_of_lt (show 64*i<256^8 by omega),true_and]

theorem scratch2_ok (h : Waiting m sp i v) :
    MemFrame m (scratch2 m sp v) [(sp+16,sp+40)] ∧ Stashed (scratch2 m sp v) sp i v := by
  unfold scratch2 Stashed
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  unfold Waiting at *
  obtain ⟨h8,h12,h48⟩ := h
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,trim,
    h8,h12,h48,true_and]

theorem add16 (s : State) (sp i : Nat) (v : List Word) (z : W32.Vector)
    (pc : s.rip=0x20b050#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (hi : sp+952≤2^47) (hw : s.mem.accessible sp 952 true)
    (r : W32.inRegs rd20afc0 s z) (u : mirrors rd20afc0 s)
    (b : Stashed s.mem sp i v) (ix : i<10) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=10 then 0x20b0a3 else 0x20af60)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=BitVec.ofNat 64 (64*(i+1)) ∧
      Live t (W32.feed v z) ∧ t.mem=s.mem := by
  rcases z with ⟨a,b',c,d,e,f,g,h⟩
  have p10 := u 10 14 (by decide)
  have p12 := u 12 5 (by decide)
  simp only [rd20afc0,W32.inRegs] at r
  obtain ⟨r7,r14,r15,r13,r9,r5,r1,r0⟩ := r
  have g10 := p10.trans r14
  have g12 := p12.trans r5
  obtain ⟨⟨u8,u12,u48⟩,u28,u32,u36,u24,u20,u16⟩ := b
  janus64_run until [0x20b0a3,0x20af60]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,?_,rfl⟩
    · simp [setRegF,Nat.mul_add,BitVec.ofNat_add]
    · simp [Live,W32.feed,setRegF,BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64)]

theorem output16 (s : State) (sp d : Nat) (pc : s.rip=0x20b0a3#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hd : d+16≤2^47) (hs : sp+48≤2^47)
    (r : Live s v) (vd : s.mem.readLE (sp+40) 8=d)
    (hr : s.mem.accessible (sp+40) 8 true) (hw : s.mem.accessible d 16 true) (hv : v.length=8) :
    ReachesRet image 0x20b0c1 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem [(d,d+16)] ∧
      outBytes t.mem d 16=(Digest.D32.serialize v).take 16 := by
  obtain ⟨a,b,c,e,_⟩ := r
  have raw : ReachesRet image 0x20b0c1 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=Portable.emit s.mem d v 4 := by
    janus64_run until [0x20b0c1]
    simp only [Portable.emit,Portable.wordBE,Seed.trim32,rev_4]
    try rfl
  refine raw.mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt]
  exact ⟨t4,Portable.emit_frame _ _ _ 4,Portable.emit_out _ _ _ 4 (by omega)⟩

end Sha.Thash
end HarnessX86.Process
