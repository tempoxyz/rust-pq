import HarnessX86.PRear
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}

theorem update16 (s : State) (sp i stop : Nat) (b x : Span)
    (pc : s.rip=0x20a8b7#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (sp+144) 4))
    (hd : s.regs 7=BitVec.ofNat 64 (s.mem.readLE (sp+156) 4))
    (hl : s.regs 5=BitVec.ofNat 64 (rear b x 16))
    (ci : s.mem.readLE (sp+4) 4=i)
    (cs : s.mem.readLE (sp+68) 4=stop) (hi : i<stop) (hs : stop<2^32)
    (top : sp+160≤2^47) (hr : s.mem.accessible sp 160 false) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=stop then 0x20a8ec else 0x20a640)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 8=BitVec.ofNat 64 (i+1) ∧
      stable [12,13,14,15] s t ∧ t.mem=s.mem ∧
      Value b16 t b ⟨s.mem,sp+144⟩ := by
  janus64_run until [0x20a8ec,0x20a640]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,by simp [stable,setRegF],rfl,?_⟩
    · simp [setRegF]
      bv_omega
    refine ⟨s.mem.readLE (sp+144) 4,?_,readLE_lt _ _ _,?_,?_⟩
    · simp [setRegF,h0]
    · change _ = s.mem.readLE (sp+144) 2
      have : s.mem.readLE (sp+144+2) 2 < 65536 := readLE_lt _ _ _
      have : s.mem.readLE (sp+144) 2 < 65536 := readLE_lt _ _ _
      rw [readLE_add _ _ 2 2];omega
    change carried16 _ _ _
    simp [carried16,setRegF,Span.get,Nat.add_assoc]
    exact ⟨Seed.cast4 _ _,Seed.cast4 _ _,Seed.cast4 _ _,next_rear b x ⟨s.mem,sp+144⟩ 16 (by decide)⟩


theorem update24 (s : State) (sp i stop : Nat) (b x : Span)
    (pc : s.rip=0x210ca1#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (sp+128) 4))
    (hd : s.regs 3=BitVec.ofNat 64 (s.mem.readLE (sp+148) 4))
    (hl : s.regs 15=BitVec.ofNat 64 (rear b x 24))
    (ci : s.regs 13=BitVec.ofNat 64 i)
    (cs : s.mem.readLE sp 4=stop) (hi : i<stop) (hs : stop<2^32)
    (top : sp+152≤2^47) (hr : s.mem.accessible sp 152 false) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=stop then 0x210ccc else 0x210a30)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 13=BitVec.ofNat 64 (i+1) ∧
      stable [12] s t ∧ t.mem=s.mem ∧
      Value b24 t b ⟨s.mem,sp+128⟩ := by
  janus64_run until [0x210ccc,0x210a30]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,by simp [stable,setRegF],rfl,?_⟩
    · simp [setRegF]
      bv_omega
    refine ⟨s.mem.readLE (sp+128) 4,?_,readLE_lt _ _ _,?_,?_⟩
    · simp [setRegF,h0]
    · change _ = s.mem.readLE (sp+128) 2
      have : s.mem.readLE (sp+128+2) 2 < 65536 := readLE_lt _ _ _
      have : s.mem.readLE (sp+128) 2 < 65536 := readLE_lt _ _ _
      rw [readLE_add _ _ 2 2];omega
    change carried24 _ _ _
    simp [carried24,setRegF,setXmmF,Span.get,Nat.add_assoc]
    exact ⟨Seed.cast4 _ _,next_rear b x ⟨s.mem,sp+128⟩ 24 (by decide)⟩


theorem update32 (s : State) (sp i stop : Nat) (b x : Span)
    (pc : s.rip=0x217453#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h0 : s.regs 0=BitVec.ofNat 64 (s.mem.readLE (sp+128) 4))
    (hd : s.regs 1=BitVec.ofNat 64 (s.mem.readLE (sp+156) 4))
    (hl : s.regs 13=BitVec.ofNat 64 (rear b x 32))
    (ci : s.regs 14=BitVec.ofNat 64 i)
    (cs : s.mem.readLE (sp+12) 4=stop) (hi : i<stop) (hs : stop<2^32)
    (top : sp+160≤2^47) (hr : s.mem.accessible sp 160 false) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=stop then 0x21748e else 0x2171a0)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 14=BitVec.ofNat 64 (i+1) ∧
      stable [5] s t ∧ t.mem=s.mem ∧
      Value b32 t b ⟨s.mem,sp+128⟩ := by
  janus64_run until [0x21748e,0x2171a0]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨h4,?_,by simp [stable,setRegF],rfl,?_⟩
    · simp [setRegF]
      bv_omega
    refine ⟨s.mem.readLE (sp+128) 4,?_,readLE_lt _ _ _,?_,?_⟩
    · simp [setRegF,h0]
    · change _ = s.mem.readLE (sp+128) 2
      have : s.mem.readLE (sp+128+2) 2 < 65536 := readLE_lt _ _ _
      have : s.mem.readLE (sp+128) 2 < 65536 := readLE_lt _ _ _
      rw [readLE_add _ _ 2 2];omega
    change carried32 _ _ _
    simp [carried32,setRegF,setXmmF,Span.get,Nat.add_assoc]
    exact ⟨Seed.cast4 _ _,Seed.cast4 _ _,Seed.cast4 _ _,next_rear b x ⟨s.mem,sp+128⟩ 32 (by decide)⟩

end Sha.Portable
end HarnessX86.Process
