import HarnessX86.OEntry64
import HarnessX86.OEnd
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

def full (z : Args) := z.len/128
def bytesDone (z : Args) := 128*full z

theorem prefixDone (e : Space z 208 64 s.mem) (pc : s.rip=0x211be0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+200)) (r : z.regs s)
    (b : Bank s.mem z.p v) (hv : v.length=8) :
    ReachesRet image 0x211ca1 s fun t =>
      readAt z t (bytesDone z) ∧ book z t.mem ∧ savedSlots z s t.mem 152 ∧
      MemFrame s.mem t.mem (z.stk 208) ∧
      Bank t.mem (z.sp+64) (run v (z.bytes s.mem) (full z)) := by
  have lo := e.low
  have hi := e.top
  have bot : 0x227db0≤bssEnd := by decide
  have sep := e.apart
  have sz := e.small
  refine chain (enter s z pc h4 r e) ?_
  rintro t tp ⟨rg,mt⟩
  have facts := initFacts e b hv
  dsimp only at facts
  rw [← mt] at facts
  obtain ⟨f,sl,bk,bt⟩ := facts
  by_cases lt : z.len<128
  · rw [ite_eq_left lt] at tp rg
    refine ReachesRet.done tp ?_
    rw [bytesDone,full,Nat.div_eq_of_lt lt,Digest.D64.nilRun]
    exact ⟨rg,bk,sl,f,bt⟩
  rw [ite_eq_right lt] at tp rg
  have et := e.keepStack f
  have room : Room z.sp z.a z.len t.mem :=
    ⟨by omega,by omega,e.align,et.wr (by omega) (by omega),et.src,e.hi,by omega,et.rom⟩
  refine (allBlocks (pad:=false) room tp rg bt hv (e.read f)
    (by omega) (by omega) (by intro a;contradiction)).mono ?_
  rintro u ⟨⟨ru,r3⟩,fu,bu⟩
  have h := r3 rfl
  simp only [regs,Bool.false_eq_true,ite_false] at ru
  exact ⟨⟨ru.1,ru.2.2.2.2.1,h,ru.2.2.2.1⟩,bk.pass fu,slots.frame sl fu (by simp [area]),
    f.trans fu (by simp [Args.stk,area];intros;omega),bu⟩

def chunk (z : Args) (m : Memory) := Tail.long.padded (z.job (bytesDone z))
  (Tail.suffix (z.job (bytesDone z)) m)

theorem chunk_spec (e : Space z 208 64 m) :
    Tail.Space Tail.long (z.job (bytesDone z)) m ∧
    ((chunk z m).length=128 ∨ (chunk z m).length=256) := by
  have a : bytesDone z≤z.len := by unfold bytesDone full;omega
  have b : z.len-bytesDone z<128 := by unfold bytesDone full;omega
  have g := e.tail (q:=Tail.long) (by decide) a b
  exact ⟨g,(Tail.sizes (Or.inr rfl) g (out_len m (z.job (bytesDone z)).endPtr _)).2⟩

theorem chunk_eq (e : Space z 208 64 m) (prev : z.prev%128=0) (v : List Word) :
    serialize (run (run v (z.bytes m) (full z)) (chunk z m) ((chunk z m).length/128)) =
      hash v z.prev (z.bytes m) :=
  job _ (chunk_spec e).1 (full z) rfl prev v

end Sha.Stream.S64
end HarnessX86.Process
