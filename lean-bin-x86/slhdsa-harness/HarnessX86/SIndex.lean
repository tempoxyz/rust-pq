import HarnessX86.SConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Index (v : S) : Prop :=
  ∀ (s : State) (sp p i a d : Nat), s.rip = BitVec.ofNat 64 v.row →
    s.regs 4 = BitVec.ofNat 64 sp → s.regs 2 = BitVec.ofNat 64 i →
    i < 35 → 0 < a → a ≤ 14 → d < 2^a →
    sp+v.save ≤ 2^47 → p+4*i+4 ≤ sp → s.mem.accessible sp v.save true →
    s.mem.accessible (p+4*i) 4 false → s.mem.readLE (sp+v.a4) 4 = a →
    s.mem.readLE (sp+v.dp) 8 = p → s.mem.readLE (p+4*i) 4 = d →
    ReachesRet image (BitVec.ofNat 64 v.idx) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 2 = BitVec.ofNat 64 i ∧
      t.regs 0 = BitVec.ofNat 64 (Forest.index i a d) ∧ t.mem = s.mem.writeLE (sp+v.digit) 4 d

macro "sf_index " v:term " until " pc:num bad:num : tactic => `(tactic| (
  intro s sp p i a d hp h4 h2 il az al dl hi ph hw hr hb ptr rd
  have val : s.mem.readLE (p+i*4) 4 = d := by rw [Nat.mul_comm i,rd]
  have sm := Forest.indexBound a i d al il dl
  unfold Forest.index at sm
  simp only [$v:term] at hi hw ptr hb
  janus64_run until [$pc,$bad]
  all_goals
    have nz : a%32 ≠ 0 := by omega
    have bound : ¬ 4294967296 ≤ i % 4294967296 * 2^(a%32) % 4294967296 + d % 4294967296 := by
      rw [Nat.mod_eq_of_lt (by omega : i<4294967296),Nat.mod_eq_of_lt (by omega : a<32)];omega
    first
    | exact False.elim (nz (by assumption))
    | exact False.elim (bound (by assumption))
    | simp [saved,setRegF,h4,h2,$v:term]
      repeat' apply And.intro
      all_goals try (rw [Nat.mod_eq_of_lt (by omega : d<4294967296)];done)
      all_goals
        apply BitVec.eq_of_toNat_eq
        simp only [Forest.index,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_shiftLeft,BitVec.toNat_ofNat,
          Nat.shiftLeft_eq,Nat.reducePow,Nat.mod_eq_of_lt (by omega : i<18446744073709551616),
          Nat.mod_eq_of_lt (by omega : i<4294967296),Nat.mod_eq_of_lt (by omega : a<32)]
        omega))

theorem index16 : Index s16 := by sf_index s16 until 0x21a17a 0x21a2e5
theorem index24 : Index s24 := by sf_index s24 until 0x21dd1d 0x21deb2
theorem index32 : Index s32 := by sf_index s32 until 0x22165a 0x2217f1

end SignF
end HarnessX86.Process
