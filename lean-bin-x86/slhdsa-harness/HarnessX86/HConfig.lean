import HarnessX86.Feed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg

/-- The three monomorphizations use the same register assignment and
relative block layout. The loop comparisons are against different immediates. -/
structure H where
  pc : Nat
  n : Nat

abbrev h16 : H := ⟨0x21a9e0,16⟩
abbrev h24 : H := ⟨0x21df90,24⟩
abbrev h32 : H := ⟨0x2218c0,32⟩

abbrev H.rnd (z : H) : ByteLoop := ⟨z.pc+0x99,z.pc+0x90,z.pc+0xf0,3,5,0,16,z.n⟩
abbrev H.pk (z : H) : ByteLoop := ⟨z.pc+0x109,z.pc+0x100,z.pc+0x161,5,13,0,16,z.n⟩
abbrev H.root (z : H) : ByteLoop := ⟨z.pc+0x179,z.pc+0x170,z.pc+0x1d0,13,12,0,16,z.n⟩
abbrev H.msg (z : H) (len : Nat) : ByteLoop := ⟨z.pc+0x1f8,z.pc+0x1f0,z.pc+0x24f,12,15,0,16,len⟩

macro "short_body " lb:num " or " full:num " or " err:num " at " off:num : tactic => `(tactic| (
  simp only [Body,Nat.add_zero]
  intro s sp src i pos pc r4 rs ri r0 hi hp hs ha hw hr hm
  have hand := and_m8 pos (by omega)
  have hm' : s.mem.readLE (sp + $off) 8 = pos := by
    simp only [Nat.add_assoc,Nat.reduceAdd] at hm
    exact hm
  janus64_run until [$lb,$full,$err]
  all_goals
    refine ⟨?_,?_⟩
    · intro r _ _
      simp [setRegF,show r ≠ 0 by omega,show r ≠ 1 by omega,show r ≠ 2 by omega]
    · simp only [feedAt,xorAt,hand,zextFeed,show pos*8%64 = 8*(pos%8) by omega,
        Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_zero,Nat.zero_add,Nat.reduceAdd]
      all_goals first | rfl | (rw [show 8*(pos%8) = 0 by omega, BitVec.shiftLeft_zero])))

macro "short_latch " hd:num " or " endPC:num " count " n:num : tactic => `(tactic| (
  simp only [Latch]
  intro s i pc hi hn
  janus64_run until [$hd,$endPC]
  · rw [ite_eq_left (by omega : i+1 = $n)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF,hr]
  · rw [ite_eq_right (by omega : i+1 ≠ $n)]
    refine ReachesRet.done rfl ⟨rfl,rfl,?_,rfl⟩
    intro r _ hr; simp [setRegF,hr]))

end HMsg
end HarnessX86.Process
