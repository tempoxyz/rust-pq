import HarnessX86.FTable
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def IndexStep (f : F) (next : Nat) : Prop :=
  ∀ (s : State) (sp p i a d : Nat), s.rip = BitVec.ofNat 64 f.head →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 2 = BitVec.ofNat 64 i →
    i < 35 → 0 < a → a ≤ 14 → d < 2^a →
    sp+f.acc ≤ 2^47 → p+4*i+4 ≤ sp → s.mem.accessible sp f.acc true →
    s.mem.accessible (p+4*i) 4 false → s.mem.readLE (sp+56) 4 = a →
    s.mem.readLE (sp+f.dp) 8 = p → s.mem.readLE (p+4*i) 4 = d →
    ReachesRet image (BitVec.ofNat 64 next) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 15 = BitVec.ofNat 64 (index i a d) ∧
      t.regs 2 = s.regs 2 ∧ t.mem = s.mem

macro "f_idx " v:term " until " pc:num bad:num : tactic => `(tactic| (
  intro s sp p i a d hp h4 h2 il az al dl hi ph hw hr hb ptr rd
  have val : s.mem.readLE (p+i*4) 4 = d := by rw [Nat.mul_comm i,rd]
  have sm := indexBound a i d al il dl
  unfold index at sm
  simp only [$v:term] at hi hw ptr
  janus64_run until [$pc,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals
    have nz : a%32 ≠ 0 := by omega
    have bound : ¬ 4294967296 ≤ i % 4294967296 * 2^(a%32) % 4294967296 + d % 4294967296 := by
      rw [Nat.mod_eq_of_lt (by omega : i<4294967296),Nat.mod_eq_of_lt (by omega : a<32)];omega
    first
    | exact False.elim (nz (by assumption))
    | exact False.elim (bound (by assumption))
    | refine ⟨?_,?_⟩
      · intro w hw ne
        simp [Stream.live] at hw
        simp [setRegF,ne,show w≠0 by omega,show w≠1 by omega]
      · apply BitVec.eq_of_toNat_eq
        simp only [index,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
          Nat.shiftLeft_eq,Nat.reducePow,Nat.mod_eq_of_lt (by omega : i<18446744073709551616),
          Nat.mod_eq_of_lt (by omega : i<4294967296),Nat.mod_eq_of_lt (by omega : a<32)]
        omega))

theorem idx16 : IndexStep f16 0x21b1d5 := by f_idx f16 until 0x21b1d5 0x21ba43
theorem idx24 : IndexStep f24 0x21e772 := by f_idx f24 until 0x21e772 0x21f197
theorem idx32 : IndexStep f32 0x22207f := by f_idx f32 until 0x22207f 0x222a64

end Forest
end HarnessX86.Process
