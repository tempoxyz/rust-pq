import HarnessX86.MHZero
import HarnessX86.DSites3
import HarnessX86.DRSites6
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

theorem words16 (s : State) (z : Args) (pc : s.rip=0x2082e4#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : first c16 z s) (al : z.sp%16=0) (hi : z.sp+464≤2^47)
    (hw : s.mem.accessible z.sp 464 true) (v : s.xmm 0=0#128) (rt : s.mem.readLE (z.sp+72) 8=z.rt)
    (ha : z.a+16≤2^47) (ra : s.mem.accessible z.a 16 false)
    (hb : z.pub+16≤2^47) (rb : s.mem.accessible z.pub 16 false)
    (nb : z.pub+16≤z.sp ∨ z.sp+464≤z.pub)
    (hc : z.rt+16≤2^47) (rc : s.mem.accessible z.rt 16 false)
    (nc : z.rt+16≤z.sp ∨ z.sp+464≤z.rt)
    (hd : z.pm+16≤2^47) (rd : s.mem.accessible z.pm 16 false)
    (nd : z.pm+16≤z.sp ∨ z.sp+464≤z.pm) :
    ReachesRet image 0x2083c0 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 0=16#64 ∧ stable rd208440.live s t ∧
      t.mem=front16 s.mem z := by
  obtain ⟨h3,h14,h5,h13⟩ := r
  have align : ∀ k : Nat,(z.sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [al,align] until [0x2083c0]
  all_goals try refine ⟨by simp [stable,rd208440,setRegF],?_⟩
  all_goals rfl

theorem link : Seed.link sch2083c0 rd208440 := by
  intro s pc
  simp only [sch2083c0,rd208440,W32.inRegs] at pc ⊢
  janus64_run until [0x208440]
  all_goals simp [stable,setRegF] <;> decide +kernel

theorem runFirst (s : State) (sp : Nat) (pc : s.rip=0x2083c0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (ix : s.regs 0=16#64) (hi : sp+368≤2^47)
    (lo : 0x227db0≤sp) (hw : s.mem.accessible (sp+112) 256 true) (r : Rom s.mem)
    (b : Bank s.mem (sp+112) (Spec.SHA256.blockWords xs)) :
    ReachesRet image 0x2084d9 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ stable rd208440.live s t ∧
      MemFrame s.mem t.mem [(sp+112+64,sp+112+256)] ∧ mirrors rd208440 t ∧
      W32.inRegs rd208440 t (W32.rounds (Spec.SHA256.schedule xs)
        (W32.beginState Spec.SHA256.H0) 64) := by
  have h : Seed.block xs 64 64=xs := by simp [Seed.block]
  rw [← h] at b ⊢
  exact Seed.run (pk:=xs) (n:=64) step2083c0 link round208440 (by simp [rd208440,sch2083c0])
    rfl rfl hi (by omega) pc h4 ix hw r b


end Sha.Message
end HarnessX86.Process
