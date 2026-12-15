import HarnessX86.RSpace
import HarnessX86.Moves
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

abbrev R.compare (r : R) := r.jump-(if r.n=16 then 9 else 10)

def Index (r : R) (s : State) (sp sig i blocks : Nat) :=
  if r.n=16 then s.regs 1 = BitVec.ofNat 64 i ∧ s.regs 14 = BitVec.ofNat 64 sig ∧
      s.mem.readLE (sp+r.safe) 8 = blocks
  else if r.n=24 then s.regs 14 = BitVec.ofNat 64 i ∧ s.regs 2 = BitVec.ofNat 64 blocks ∧
      s.mem.readLE (sp+48) 8 = sig
  else s.regs 2 = BitVec.ofNat 64 i ∧ s.regs 1 = BitVec.ofNat 64 blocks ∧ s.regs 14 = BitVec.ofNat 64 sig

def startChain (r : R) (m : Memory) (sp sig i : Nat) :=
  let m := copyMem m (sp+r.x) (sig+i*r.n) r.n
  let m := m.writeLE (sp+r.kp+4) 4 i
  if r.n=24 then m else m.writeLE (sp+r.idx) 8 i

def Load (r : R) : Prop :=
  ∀ (s : State) (sp sig p i j blocks : Nat), s.rip = BitVec.ofNat 64 r.head →
    s.regs 4 = BitVec.ofNat 64 sp → Index r s sp sig i blocks → sp%16 = 0 →
    i < blocks → blocks < 256 → j ≤ 15 →
    bssEnd+1024 ≤ sp → sp+r.acc ≤ 2^47 → p+4*i+4 ≤ sp →
    sig+i*r.n+r.n ≤ 2^47 → (sig+i*r.n+r.n ≤ sp ∨ sp+r.acc ≤ sig+i*r.n) →
    s.mem.accessible sp r.acc true → s.mem.accessible (p+4*i) 4 false →
    s.mem.accessible (sig+i*r.n) r.n false →
    s.mem.readLE (sp+r.dp) 8 = p → s.mem.readLE (p+4*i) 4 = j →
    ReachesRet image (BitVec.ofNat 64 r.compare) s fun t =>
      Stream.Keep r.jr s t ∧ t.regs r.jr = BitVec.ofNat 64 j ∧ t.mem = startChain r s.mem sp sig i

macro "r_load " v:term " to " cmp:num " errors " size:num overflow:num : tactic => `(tactic| (
  intro s sp sig p i j blocks pc r4 ridx al il cl jh lo hi ph sh sep hw hr hs rp rd
  simp [Index,$v:term] at ridx
  obtain ⟨e0,e1,e2⟩ := ridx
  dsimp only [$v:term] at hi sh sep hw hs rp
  have align : ∀ k : Nat, (sp+k) % 16 = k % 16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  have dr : s.mem.readLE (p+i*4) 4 = j := by rw [Nat.mul_comm i,rd]
  janus64_run [align,al] until [$cmp,$size,$overflow]
  refine ReachesRet.done rfl ⟨?_,?_,?_⟩
  · intro a ha ne
    simp [Stream.live] at ha
    dsimp only [$v:term] at ne
    simp [setRegF,$v:term,ne,show a ≠ 0 by omega,show a ≠ 1 by omega,show a ≠ 6 by omega]
  · simp [setRegF,$v:term]; bv_omega
  · have ok : (BitVec.ofNat 64 i >>> 32).toNat = 0 := by
      rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow];omega
    rw [ite_eq_left ok,show (BitVec.setWidth 32 (BitVec.ofNat 64 i)).toNat%4294967296 = i by
      rw [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega]
    first
    | rw [store16];rfl
    | rw [show (i+i*2)*8 = i*24 by omega,store24 s.mem _ (sp+80)];rfl
    | rw [store32 s.mem _ (sp+336)];rfl))

theorem load16 : Load v16 := by r_load v16 to 0x21bc90 errors 0x21c1ec 0x21c1f6
theorem load24 : Load v24 := by r_load v24 to 0x21f42a errors 0x21fa05 0x21fa0f
theorem load32 : Load v32 := by r_load v32 to 0x222cd6 errors 0x2232ae 0x2232b8

end Recovery
end HarnessX86.Process
