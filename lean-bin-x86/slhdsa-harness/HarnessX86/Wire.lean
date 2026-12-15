import HarnessX86.Input
import HarnessX86.Stdout
import HarnessX86.Shared
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Wire

variable {s : State} {b : Boot} {op set : BitVec 8} {left right ctx msg : Bytes} {a n sp : Nat}

abbrev data : Nat := inputBase+2
abbrev start (a n : Nat) := data+a+n
abbrev ctxPtr (a n : Nat) := start a n+1

def encode (left right ctx msg : Bytes) :=
  left ++ right ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

theorem size (left right ctx msg : Bytes) (la : left.length = a) (ln : right.length = n) :
    (encode left right ctx msg).length+2=3+a+n+ctx.length+msg.length := by
  simp [encode,la,ln];omega

structure Payload (m : Memory) (a n : Nat) (left right ctx msg : Bytes) : Prop where
  first : outBytes m data a = left
  second : outBytes m (data+a) n = right
  ctxLen : m.readLE (start a n) 1 = ctx.length
  context : outBytes m (ctxPtr a n) ctx.length = ctx
  message : outBytes m (ctxPtr a n+ctx.length) msg.length = msg

theorem payload (r : AtSet b op set (encode left right ctx msg) s) (h1 : left.length=a)
    (h2 : right.length=n) (hc : ctx.length < 256)
    (hi : 3+a+n+ctx.length+msg.length < inputSize) : Payload s.mem a n left right ctx msg := by
  have e := r.payload (by rw [size _ _ _ _ h1 h2];exact hi)
  unfold encode at e
  simp only [List.length_append,h1,h2,List.length_cons,List.length_nil,Nat.zero_add] at e
  rw [out_join _ _ _ msg.length,out_join _ _ _ ctx.length,out_join _ _ _ 1,out_join _ _ a n] at e
  obtain ⟨any,m⟩ := List.append_inj e (by simp [out_len,h1,h2] <;> omega)
  obtain ⟨pre,c⟩ := List.append_inj any (by simp [out_len,h1,h2])
  obtain ⟨pair,l⟩ := List.append_inj pre (by simp [out_len,h1,h2])
  obtain ⟨key,t⟩ := List.append_inj pair (by simp [out_len,h1])
  simp only [Nat.add_assoc,K.src] at c m l
  refine ⟨key,t,?_,?_,?_⟩
  · simp [outBytes] at l
    rw [readLE_one]
    have h := congrArg BitVec.toNat l
    simpa [start,data,inputBase,Nat.add_assoc,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hc] using h
  · simpa [data,ctxPtr,start,inputBase,Nat.add_assoc] using c
  · simpa [data,ctxPtr,start,inputBase,Nat.add_assoc] using m

theorem stack (hb : b.Valid) {xs : Bytes} (r : AtSet b op set xs s) :
    ∃ sp, s.regs 4 = BitVec.ofNat 64 sp ∧ bssEnd+240000 ≤ sp ∧ sp+224 < 2^47 ∧
      sp%16 = 0 ∧ s.mem.accessible (sp-240000) (240000+224) true ∧ s.mem.accessible inputBase inputSize false := by
  obtain ⟨lo,hi,al⟩ := hb
  have hw := stack_range s.mem _ r.regs lo hi
  unfold stackSize at lo hw
  refine ⟨(b.raw.regs 4).toNat-224,?_,by omega,by omega,by omega,
    accessible_mono _ hw (by omega) (by omega),accessible_read_of_write _ (input_access _ _ 0 r.regs (by decide))⟩
  rw [r.sp];bv_omega

def Invoke (id pc par ret a n : Nat) : Prop :=
  ∀ (s : State) (sp ml cl : Nat), s.rip = BitVec.ofNat 64 (target id) →
    s.regs 0 = 2#64 → s.regs 10 = BitVec.ofNat 64 (3+a+n+cl+ml) →
    s.regs 4 = BitVec.ofNat 64 sp → cl < 256 → 3+a+n+cl+ml < inputSize →
    s.mem.readLE (start a n) 1 = cl → s.mem.accessible (start a n) 1 false →
    8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image (BitVec.ofNat 64 pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 par ∧
      t.regs 6 = BitVec.ofNat 64 (ctxPtr a n+cl) ∧ t.regs 2 = BitVec.ofNat 64 ml ∧
      t.regs 1 = BitVec.ofNat 64 n ∧ t.regs 8 = BitVec.ofNat 64 (ctxPtr a n) ∧
      t.regs 9 = BitVec.ofNat 64 cl ∧ t.mem = s.mem.writeLE (sp-8) 8 ret

macro "wire_invoke" : tactic => `(tactic| (
  intro s sp ml cl pc h0 h10 h4 hc len bytel rd lo hi wr
  simp only [start,data,inputBase,inputSize,Nat.reduceAdd] at h10 len bytel rd
  simp only [ctxPtr,start,data,inputBase,Nat.reduceAdd]
  janus64_run
  all_goals first | rfl | bv_omega))

theorem call0 : Invoke 0 0x225520 0x2006d8 0x205869 32 7856 := by wire_invoke
theorem call1 : Invoke 1 0x225520 0x2006b0 0x205869 32 17088 := by wire_invoke
theorem call2 : Invoke 2 0x225c30 0x200728 0x20582c 48 16224 := by wire_invoke
theorem call3 : Invoke 3 0x225c30 0x200700 0x20582c 48 35664 := by wire_invoke
theorem call4 : Invoke 4 0x226300 0x200778 0x20588d 64 29792 := by wire_invoke
theorem call5 : Invoke 5 0x226300 0x200750 0x20588d 64 49856 := by wire_invoke
theorem call6 : Invoke 6 0x224250 0x2006d8 0x2058ae 32 7856 := by wire_invoke
theorem call7 : Invoke 7 0x224250 0x2006b0 0x2058ae 32 17088 := by wire_invoke
theorem call8 : Invoke 8 0x2246b0 0x200728 0x2058f0 48 16224 := by wire_invoke
theorem call9 : Invoke 9 0x2246b0 0x200700 0x2058f0 48 35664 := by wire_invoke
theorem call10 : Invoke 10 0x224d70 0x200778 0x2058cf 64 29792 := by wire_invoke
theorem call11 : Invoke 11 0x224d70 0x200750 0x2058cf 64 49856 := by wire_invoke

end Wire
end HarnessX86.Process
