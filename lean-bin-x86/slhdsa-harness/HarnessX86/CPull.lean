import HarnessX86.CConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def Pull (r : C) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 r.perm → s.regs 4 = BitVec.ofNat 64 sp →
    sp+r.v.save ≤ 2^47 → s.mem.accessible sp r.v.save true →
    ReachesRet image (BitVec.ofNat 64 r.update) s fun t =>
      Stream.Keep r.ix s t ∧ MemFrame s.mem t.mem [(sp+r.tmp,sp+r.tmp+r.n)] ∧
      outBytes t.mem (sp+r.tmp) r.n = outBytes s.mem (sp+r.aa) r.n

theorem pull16 : Pull c16 := by
  intro s sp pc _ _ _
  exact ReachesRet.done pc ⟨fun _ _ _=>rfl,MemFrame.refl _ _,rfl⟩


theorem byte24 : Stream.Pull 0x21d86c 0x21d530 14 176 224 24 888 := by
  stream_pull 0x21d86c until 0x21d530 from 224 count 24

theorem init24 (s : State) (pc : s.rip = 0x21d826#64) :
    ReachesRet image 0x21d86c s fun t =>
      Stream.Keep 14 s t ∧ t.regs 0=0 ∧ t.regs 14=0 ∧ t.mem=s.mem := by
  janus64_run until [0x21d86c]
  intro w a b
  simp [Stream.live] at a
  simp [setRegF,b,show w≠0 by omega]

theorem pull24 : Pull c24 := by
  intro s sp pc h4 hi hw
  refine chain (init24 s pc) ?_
  rintro t tp ⟨k,t0,ti,m⟩
  refine (byte24.loop (by decide) (by decide) sp hi 24 t 0 rfl tp
    ((k 4 (by decide) (by decide)).trans h4) t0 ti (by rw [m];exact hw)).mono ?_
  rintro u ⟨ku,mu⟩
  rw [m] at mu
  exact ⟨k.trans ku,by rw [mu];exact copy_frame ..,by rw [mu];exact copy_out ..⟩

theorem byte32 : Stream.Pull 0x22118c 0x220e50 13 144 208 32 1016 := by
  stream_pull 0x22118c until 0x220e50 from 208 count 32

theorem init32 (s : State) (pc : s.rip = 0x221142#64) :
    ReachesRet image 0x22118c s fun t =>
      Stream.Keep 13 s t ∧ t.regs 0=0 ∧ t.regs 13=0 ∧ t.mem=s.mem := by
  janus64_run until [0x22118c]
  intro w a b
  simp [Stream.live] at a
  simp [setRegF,b,show w≠0 by omega]

theorem pull32 : Pull c32 := by
  intro s sp pc h4 hi hw
  refine chain (init32 s pc) ?_
  rintro t tp ⟨k,t0,ti,m⟩
  refine (byte32.loop (by decide) (by decide) sp hi 32 t 0 rfl tp
    ((k 4 (by decide) (by decide)).trans h4) t0 ti (by rw [m];exact hw)).mono ?_
  rintro u ⟨ku,mu⟩
  rw [m] at mu
  exact ⟨k.trans ku,by rw [mu];exact copy_frame ..,by rw [mu];exact copy_out ..⟩


end SignChain
end HarnessX86.Process
