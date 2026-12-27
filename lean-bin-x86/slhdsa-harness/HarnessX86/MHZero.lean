import HarnessX86.MHFront
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def init16 (s : State) (z : Args) :=
  let m := s.mem.writeLE (z.sp+64) 8 (z.buf c16)
  let m := m.writeLE (z.sp+176) 16 0
  let m := m.writeLE (z.sp+192) 16 0
  let m := m.writeLE (z.sp+208) 16 0
  let m := m.writeLE (z.sp+224) 16 0
  let m := m.writeLE (z.sp+240) 16 0
  let m := m.writeLE (z.sp+256) 16 0
  let m := m.writeLE (z.sp+272) 16 0
  let m := m.writeLE (z.sp+288) 16 0
  let m := m.writeLE (z.sp+304) 16 0
  let m := m.writeLE (z.sp+320) 16 0
  let m := m.writeLE (z.sp+336) 16 0
  let m := m.writeLE (z.sp+352) 16 0
  m

def zeroArea (sp : Nat) := [(sp+64,sp+72),(sp+176,sp+368)]

theorem zero16 (s : State) (z : Args) (pc : s.rip=0x20826f#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : outerRegs c16 z s) (al : z.sp%16=0) (hi : z.sp+464≤2^47)
    (hw : s.mem.accessible z.sp 464 true) :
    ReachesRet image 0x2082e4 s fun t =>
      t.regs=s.regs ∧ t.xmm 0=0#128 ∧ t.mem=init16 s z := by
  have h12 := r.1
  have align : ∀ k : Nat,(z.sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [al,align] until [0x2082e4]
  all_goals rfl

theorem init16_ok (s : State) (z : Args) (hi : z.buf c16<2^47) :
    MemFrame s.mem (init16 s z) (zeroArea z.sp) ∧ (init16 s z).readLE (z.sp+64) 8=z.buf c16 := by
  unfold init16
  constructor
  · iterate 13 apply memFrame_write_in _ _ _ _ (by simp [zeroArea] <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp (disch:=omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,Nat.mod_eq_of_lt
    (show z.buf c16<256^8 by omega)]

def front16 (m : Memory) (z : Args) :=
  let t := m.writeLE (z.sp+112) 16 (pack4 (m.readLE z.a 16))
  let t := t.writeLE (z.sp+128) 16 (pack4 (m.readLE z.pub 16))
  let t := t.writeLE (z.sp+144) 16 (pack4 (m.readLE z.rt 16))
  t.writeLE (z.sp+160) 16 (pack4 (m.readLE z.pm 16))

theorem front16_ok (e : Env c16 z m) (cut : 16≤z.len) :
    MemFrame m (front16 m z) [(z.sp+112,z.sp+176)] ∧
    Bank (front16 m z) (z.sp+112) (Spec.SHA256.blockWords (z.front c16)) := by
  constructor
  · unfold front16
    iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  apply W32.of_swaps
  rw [Args.front,Args.triple,Args.part,← e.rand.val,← e.pub.val,← e.root.val,← (e.msg.slice cut).1]
  simp only [c16]
  rw [W32.swaps_join _ _ 12 4 (by simp [out_len]),W32.swaps_join _ _ 8 4 (by simp [out_len]),
    W32.swaps_join _ _ 4 4 (by rw [out_len]),out_join _ _ 48 16,out_join _ _ 32 16,out_join _ _ 16 16]
  unfold front16
  simp (disch:=omega) only [W32.swap_four,Nat.add_assoc,Nat.reduceAdd,out_stable,out_store]


end Sha.Message
end HarnessX86.Process
