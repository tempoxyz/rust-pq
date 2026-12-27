import HarnessX86.EBoth
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def move64 (m : Memory) (a d : Nat) (orig : Memory) :=
  let m := m.writeLE d 16 (orig.readLE a 16)
  let m := m.writeLE (d+16) 16 (orig.readLE (a+16) 16)
  let m := m.writeLE (d+32) 16 (orig.readLE (a+32) 16)
  m.writeLE (d+48) 16 (orig.readLE (a+48) 16)

theorem move64_ok (m : Memory) (a d : Nat) (orig : Memory) :
    MemFrame m (move64 m a d orig) [(d,d+64)] ∧
    outBytes (move64 m a d orig) d 64=outBytes orig a 64 := by
  unfold move64
  constructor
  · iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [out_join _ d 48 16,out_store,out_stable _ _ _ _ _ _ (by omega),
    out_join _ d 32 16,out_store,out_stable _ _ _ _ _ _ (by omega),
    out_join _ d 16 16,out_store,out_stable _ _ _ _ _ _ (by omega),
    out_store,out_join orig a 48 16,out_join orig a 32 16,out_join orig a 16 16]
  simp only [out_read]

def publish (m : Memory) (sp d a n : Nat) (v : List Spec.SHA256.Word) :=
  move64 (W32.writeState (copyMem m (d+seedAt n) a n) (d+smallAt n) v) (sp+32) d m

theorem publish_ok (sz : n=24 ∨ n=32) (b : Bank m (sp+32) (long pk n))
    (src : outBytes m a n=pk) :
    MemFrame m (publish m sp d a n (short pk n)) [(d,d+96+n)] ∧
    Cached (publish m sp d a n (short pk n)) d n pk := by
  have q := copy_frame m (d+seedAt n) a n
  have r := W32.writeState_frame (copyMem m (d+seedAt n) a n) (d+smallAt n) (short pk n)
  obtain ⟨f,e⟩ := move64_ok (W32.writeState (copyMem m (d+seedAt n) a n)
    (d+smallAt n) (short pk n)) (sp+32) d m
  have sd : smallAt n+32≤96+n ∧ 64≤smallAt n ∧ seedAt n+n≤96+n ∧ 64≤seedAt n ∧
      (seedAt n+n≤smallAt n ∨ smallAt n+32≤seedAt n) := by rcases sz with rfl|rfl <;> decide
  have len := (congrArg List.length src.symm).trans (out_len _ _ _)
  unfold publish
  refine ⟨(q.trans r (rs'':=[(d+64,d+96+n)]) (by simp;intros;omega)).trans f (by simp;intros;omega),
    len,(W32.state_ok _ _ _ (short_len _ _)).pass f (by simp [short_len];omega),
    fun _ => b.move e (by rw [long_len];decide),?_⟩
  rw [bytes_frame f _ _ (by simp;omega),bytes_frame r _ _ (by simp;omega),copy_out,src]

theorem trim32 (x : BitVec 32) : x.toNat%4294967296=x.toNat := Nat.mod_eq_of_lt x.isLt

theorem store24 (s : State) (sp d a : Nat) (v : List Spec.SHA256.Word)
    (pc : s.rip=0x20e902#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (x : s.mem.readLE (sp+16) 8=a) (y : s.mem.readLE (sp+24) 8=d)
    (al : sp%16=0) (hs : sp+96≤2^47) (ha : a+24≤2^47) (hd : d+120≤2^47)
    (ns : sp+96≤d ∨ d+120≤sp) (ne : a+24≤d ∨ d+120≤a)
    (hr : s.mem.accessible sp 96 false) (ra : s.mem.accessible a 24 false)
    (hw : s.mem.accessible d 120 true) (r : topReady s sp v) :
    ReachesRet image 0x20e962 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=publish s.mem sp d a 24 v := by
  obtain ⟨⟨r13,r15,r5,r14,r12,r3⟩,g6,g7⟩ := r
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x20e962]
  all_goals simp only [trim32,Process.store24 s.mem a (d+96)]
  rfl


theorem store32 (s : State) (sp d a : Nat) (v : List Spec.SHA256.Word)
    (pc : s.rip=0x214fa7#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (x : s.mem.readLE (sp+16) 8=a) (y : s.mem.readLE (sp+24) 8=d)
    (al : sp%16=0) (hs : sp+96≤2^47) (ha : a+32≤2^47) (hd : d+128≤2^47)
    (ns : sp+96≤d ∨ d+128≤sp) (_ne : a+32≤d ∨ d+128≤a)
    (hr : s.mem.accessible sp 96 false) (ra : s.mem.accessible a 32 false)
    (hw : s.mem.accessible d 128 true) (r : topReady s sp v) :
    ReachesRet image 0x215007 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=publish s.mem sp d a 32 v := by
  obtain ⟨⟨r13,r15,r5,r14,r12,r3⟩,g6,g7⟩ := r
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x215007]
  all_goals simp only [trim32,Process.store32 s.mem a (d+64)]
  rfl

end Sha.Seed
end HarnessX86.Process
