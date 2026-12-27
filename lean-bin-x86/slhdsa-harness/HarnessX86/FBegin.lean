import HarnessX86.FToSeed
import HarnessX86.FStart
import HarnessX86.FLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

structure Setup (f : F) (z : Args) (m : Memory) (ptr : Nat) : Prop extends Meta f z m where
  ptr : m.readLE (z.sp+f.dp) 8 = ptr
  layer : m.readLE (z.sp+24) 4 = z.layer
  tree : m.readLE (z.sp+f.tree) 8 = z.tree
  kp : m.readLE (z.sp+20) 4 = z.kp

def setM (f : F) (z : Args) (m : Memory) :=
  let m := (m.writeLE (z.sp+f.a) 8 z.a).writeLE (z.sp+f.stride) 8 (z.a+1)
  let m := (m.writeLE (z.sp+f.be) 8 (revBytesNat 8 z.tree)).writeLE (z.sp+36) 4 (revBytesNat 4 z.layer)
  ((m.writeLE (z.sp+52) 4 3).writeLE (z.sp+32) 4 (revBytesNat 4 3)).writeLE (z.sp+28) 4 (revBytesNat 4 z.kp)

def Begin (f : F) : Prop :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip = BitVec.ofNat 64 f.seeded →
    s.regs 4 = BitVec.ofNat 64 z.sp → SeedRegs z s → Setup f z s.mem ptr →
    s.mem.readLE (z.ad+12) 4 = 3 → 0 < z.k → z.k ≤ 35 → z.a ≤ 14 →
    z.sp+f.frame+24 ≤ z.ad → z.ad+20 ≤ 2^47 → s.mem.accessible z.sp f.frame true →
    s.mem.accessible z.ad 20 false →
    ReachesRet image (BitVec.ofNat 64 f.head) s fun t =>
      AtHead f z t 0 ∧ t.mem = setM f z s.mem

macro "f_begin " v:term " at " hd:num last:num : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨h3,h5,h13,h14⟩ ⟨_,_,hl,ht,hk⟩ hw3 kz kk ha lo hi hw hr
  simp only [$v:term,F.frame,Nat.reduceAdd,Nat.add_assoc] at ht lo hw
  have ly : revBytesNat 4 z.layer < 4294967296 := rev_bound _ _
  have kp : revBytesNat 4 z.kp < 4294967296 := rev_bound _ _
  janus64_run until [$hd,$last]
  all_goals try (exfalso;bv_omega)
  refine ⟨⟨⟨h4,h13,h5,?_,?_⟩,rfl⟩,?_⟩
  · simp [setRegF,$v:term]; bv_omega
  · simp [setRegF,$v:term]; bv_omega
  · have a : z.a < 4294967296 := by omega
    have b : z.layer < 4294967296 := hl ▸ readLE_lt s.mem (z.sp+24) 4
    have d : z.kp < 4294967296 := hk ▸ readLE_lt s.mem (z.sp+20) 4
    have tr : z.tree < 18446744073709551616 := by rw [← ht];exact readLE_lt ..
    have ty : revBytesNat 4 3 < 4294967296 := rev_bound _ _
    rw [Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt tr,Nat.mod_eq_of_lt d,
      Nat.mod_eq_of_lt ly,Nat.mod_eq_of_lt kp,Nat.mod_eq_of_lt ty]
    rfl))

theorem begin16 : Begin f16 := by f_begin f16 at 0x21b1b9 0x21b91b
theorem begin24 : Begin f24 := by f_begin f24 at 0x21e759 0x21f06b
theorem begin32 : Begin f32 := by f_begin f32 at 0x222066 0x22294b

end Forest
end HarnessX86.Process
