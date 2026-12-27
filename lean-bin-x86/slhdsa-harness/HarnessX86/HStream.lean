import HarnessX86.Stream
import HarnessX86.HFeed16
import HarnessX86.HFeed24
import HarnessX86.HFeed32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

macro "stream_latch " hd:num " or " done:num : tactic => `(tactic| (
  intro s i pc hi hn len bound
  have h3 := bound rfl
  janus64_run until [$hd,$done]
  · rw [ite_eq_left (by bv_omega)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF,hr]
  · rw [ite_eq_right (by bv_omega)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF,hr]))

macro "stream_full " n:num " at " point:num : tactic => `(tactic| (
  simp only [Stream.Full,Nat.add_zero]
  intro s sp a i pc h4 hs hi h0 hb hl lo up ha hw hr hm
  have hm' : s.mem.readLE (sp+$point) 8 = 135 := hm
  have b : s.regs $n = BitVec.ofNat 64 (sp + ($point-200)) := hb
  janus64_run until [0x21a3c0]
  all_goals first | bv_omega | (simp [saved,setRegF,feedAt,xorAt,zextFeed,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] <;> bv_omega)))

macro "stream_reset " lb:num : tactic => `(tactic| (
  intro s sp pc h4 up hw
  simp only [Nat.add_assoc,Nat.reduceAdd] at up hw ⊢
  janus64_run until [$lb]
  all_goals simp [saved,setRegF]))


theorem msg16 (len : Nat) : Stream.Code (h16.msg len) 14 0x21ac1f true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg16body len,?_,?_,?_⟩
  · stream_latch 0x21abd8 or 0x21ac2f
  · stream_full 14 at 216
  · stream_reset 0x21abd0

theorem msg24 (len : Nat) : Stream.Code (h24.msg len) 14 0x21e1cf true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg24body len,?_,?_,?_⟩
  · stream_latch 0x21e188 or 0x21e1df
  · stream_full 14 at 216
  · stream_reset 0x21e180

theorem msg32 (len : Nat) : Stream.Code (h32.msg len) 14 0x221aff true := by
  refine ⟨by simp,by simp [Stream.live],by simp [Stream.live],by simp,by decide,msg32body len,?_,?_,?_⟩
  · stream_latch 0x221ab8 or 0x221b0f
  · stream_full 14 at 216
  · stream_reset 0x221ab0

end HMsg
end HarnessX86.Process
