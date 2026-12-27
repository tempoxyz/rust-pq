import HarnessX86.ZConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

abbrev Z.preHash (v : Z) := if v.n=16 then v.rRead else v.rRead+32

def Take (v : Z) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.perm → s.regs 4=BitVec.ofNat 64 sp →
    sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    ReachesRet image (BitVec.ofNat 64 v.rRead) s fun t =>
      t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧
      t.regs 14=s.regs 14 ∧ t.mem=copyMem s.mem (sp+v.stage) (sp+v.aa) v.n

theorem take16 : Take z16 := by
  intro s sp pc h4 hi wr
  simp at hi wr
  janus64_run until [0x2192e6]
  rw [show z16.stage=48 from rfl,← Forest.pack16 s.mem (sp+160) (sp+48)]
  simp only [byteWrites,s32,s64,Forest.trim32,Nat.add_assoc,Nat.reduceAdd]


theorem byte24 : Stream.Pull 0x21cd38 0x21cd52 12 144 224 24 888 := by
  stream_pull 0x21cd38 until 0x21cd52 from 224 count 24

theorem takeInit24 (s : State) (pc : s.rip=0x21ccf5#64) :
    ReachesRet image 0x21cd38 s fun t =>
      Stream.Keep 12 s t ∧ t.regs 0=0 ∧ t.regs 12=0 ∧ t.mem=s.mem := by
  janus64_run until [0x21cd38]
  intro x w ne
  simp [Stream.live] at w
  simp [setRegF,ne,show x≠0 by omega]

theorem take24 : Take z24 := by
  intro s sp pc h4 hi wr
  refine chain (takeInit24 s pc) ?_
  rintro t tp ⟨k,t0,ti,mt⟩
  refine (byte24.loop (by decide) (by decide) sp hi 24 t 0 rfl tp
    ((k 4 (by decide) (by decide)).trans h4) t0 ti (by rw [mt];exact wr)).mono ?_
  rintro u ⟨ku,mu⟩
  have h := k.trans ku
  rw [mt] at mu
  exact ⟨h 4 (by decide) (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 14 (by decide) (by decide),mu⟩


theorem byte32 : Stream.Pull 0x220638 0x220652 12 144 208 32 1016 := by
  stream_pull 0x220638 until 0x220652 from 208 count 32

theorem takeInit32 (s : State) (pc : s.rip=0x2205f1#64) :
    ReachesRet image 0x220638 s fun t =>
      Stream.Keep 12 s t ∧ t.regs 0=0 ∧ t.regs 12=0 ∧ t.mem=s.mem := by
  janus64_run until [0x220638]
  intro x w ne
  simp [Stream.live] at w
  simp [setRegF,ne,show x≠0 by omega]

theorem take32 : Take z32 := by
  intro s sp pc h4 hi wr
  refine chain (takeInit32 s pc) ?_
  rintro t tp ⟨k,t0,ti,mt⟩
  refine (byte32.loop (by decide) (by decide) sp hi 32 t 0 rfl tp
    ((k 4 (by decide) (by decide)).trans h4) t0 ti (by rw [mt];exact wr)).mono ?_
  rintro u ⟨ku,mu⟩
  have h := k.trans ku
  rw [mt] at mu
  exact ⟨h 4 (by decide) (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 14 (by decide) (by decide),mu⟩

def savedR (v : Z) (m : Memory) (sp : Nat) :=
  if v.n=16 then m else copyMem m (sp+v.s.r) (sp+v.stage) v.n

def Deliver (v : Z) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 v.rRead → s.regs 4=BitVec.ofNat 64 sp →
    sp%16=0 → sp+v.s.save≤2^47 → s.mem.accessible sp v.s.save true →
    ReachesRet image (BitVec.ofNat 64 v.preHash) s fun t =>
      t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 14=s.regs 14 ∧
      t.mem=savedR v s.mem sp

theorem deliver16 : Deliver z16 := by
  intro s sp pc _ _ _ _
  exact ReachesRet.done pc ⟨rfl,rfl,rfl,rfl,rfl⟩


theorem deliver24 : Deliver z24 := by
  intro s sp pc h4 al hi wr
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp at hi wr
  janus64_run [align,al] until [0x21cd72]
  exact ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,store24 s.mem (sp+144) (sp+768)⟩

theorem deliver32 : Deliver z32 := by
  intro s sp pc h4 al hi wr
  have align : ∀ k : Nat, (sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  simp at hi wr
  janus64_run [align,al] until [0x220672]
  exact ReachesRet.done rfl ⟨rfl,rfl,rfl,rfl,store32 s.mem (sp+144) (sp+880)⟩

end PrfMsg
end HarnessX86.Process
