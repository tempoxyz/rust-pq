import HarnessX86.FInputs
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

def setupM (f : F) (z : Args) (m : Memory) (p : Nat) :=
  let a := z.sp+f.aa
  let m := (m.writeLE (z.sp+f.dp) 8 p).writeLE (z.sp+24) 4 z.layer
  let m := ((m.writeLE (a+8) 4 z.layer).writeLE (z.sp+f.tree) 8 z.tree).writeLE a 8 z.tree
  let m := ((m.writeLE (a+12) 4 4).writeLE (z.sp+20) 4 z.kp).writeLE (a+16) 4 z.kp
  (m.writeLE (a+20) 8 0).writeLE (z.sp-8) 8 f.seeded

def SeedRegs (z : Args) (s : State) :=
  s.regs 3 = BitVec.ofNat 64 z.ad ∧ s.regs 5 = BitVec.ofNat 64 z.a ∧
  s.regs 13 = BitVec.ofNat 64 z.seed ∧ s.regs 14 = BitVec.ofNat 64 z.k

theorem SeedRegs.pass (h : SeedRegs z s) (b : saved s t) : SeedRegs z t :=
  ⟨b.r3.trans h.1,b.r5.trans h.2.1,b.r13.trans h.2.2.1,b.r14.trans h.2.2.2⟩

def ToSeed (f : F) : Prop :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip = BitVec.ofNat 64 f.b2.done →
    s.regs 4 = BitVec.ofNat 64 z.sp → s.regs 5 = BitVec.ofNat 64 z.a →
    Meta f z s.mem → Caller f z s.mem → Point z s.mem → s.mem.readLE (z.sp+f.aa+8) 8 = ptr →
    8 ≤ z.sp → z.sp+f.frame+24 ≤ 2^47 → z.sp+f.frame+24 ≤ z.ad → z.ad+20 ≤ 2^47 →
    z.k ≤ 35 → z.tree < 2^64 → z.layer < 2^32 → z.kp < 2^32 →
    s.mem.accessible (z.sp-8) (8+f.frame+24) true → s.mem.accessible z.ad 20 false →
    ReachesRet image (BitVec.ofNat 64 f.hash.seed) s fun t =>
      SeedRegs z t ∧ t.regs 4 = BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (z.sp+f.acc) ∧
      t.regs 6 = BitVec.ofNat 64 z.seed ∧ t.regs 2 = BitVec.ofNat 64 (z.sp+f.aa) ∧
      t.mem = setupM f z s.mem ptr

macro "f_toseed " v:term " to " dst:num : tactic => `(tactic| (
  rintro s z ptr pc h4 h5 ⟨_,_,_,_,hk,_⟩ ⟨_,hs,ha⟩ ⟨ht,hl,_,hx⟩ hp lo top sep hi kk tr ly kp hw rd
  simp only [$v:term,F.frame,Nat.add_assoc,Nat.reduceAdd] at hs ha hp top sep hw
  janus64_run until [$dst]
  all_goals simp [SeedRegs,setRegF,h5]
  refine ⟨by bv_omega,by bv_omega,by bv_omega,by bv_omega,?_⟩
  rw [Nat.mod_eq_of_lt (show z.layer<4294967296 from ly),Nat.mod_eq_of_lt (show z.kp<4294967296 from kp)]
  rfl))

theorem toSeed16 : ToSeed f16 := by f_toseed f16 to 0x21c200
theorem toSeed24 : ToSeed f24 := by f_toseed f24 to 0x21fa20
theorem toSeed32 : ToSeed f32 := by f_toseed f32 to 0x2232d0

end Forest
end HarnessX86.Process
