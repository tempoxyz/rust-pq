import HarnessX86.MHSmall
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

def holding (q : Config) (z : Args) (s : State) :=
  keep q z s ∧ (q.wide=true → s.regs 14=BitVec.ofNat 64 z.d)

def loaded (q : Config) (s : State) (ptr : Nat) :=
  if q.wide then s.regs 1=BitVec.ofNat 64 ptr ∧ s.regs 9=BitVec.ofNat 64 (3*q.n)
  else s.regs 8=BitVec.ofNat 64 ptr ∧ s.regs 3=BitVec.ofNat 64 (3*q.n)

def rCopy (q : Config) (z : Args) (m : Memory) (ptr : Nat) :=
  insert q m (z.sp+q.buf) ptr (2*q.n) z.rt

def Root (q : Config) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 q.third →
    s.regs 4=BitVec.ofNat 64 z.sp → keep q z s →
    s.mem.readLE (z.sp+q.buf) 8=4*q.n →
    s.mem.readLE (z.sp+q.buf+8) 8=ptr → s.mem.readLE (z.sp+q.buf+16) 8=2*q.n →
    s.mem.readLE (z.sp+q.rootAt) 8=z.rt → s.mem.readLE (z.sp+q.ds) 8=z.d →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) (8+q.frame) true →
    z.rt+q.n≤2^47 → s.mem.accessible z.rt q.n false →
    ptr+4*q.n≤z.sp-8 → s.mem.accessible (ptr+2*q.n) q.n true →
    (z.rt+q.n≤ptr ∨ ptr+4*q.n≤z.rt) → 1≤z.len → z.len<q.cut →
    ReachesRet image (BitVec.ofNat 64 (if z.len≤q.n then q.cp else 0x208a00)) s fun t =>
      holding q z t ∧
      if z.len≤q.n then t.regs 4=BitVec.ofNat 64 z.sp ∧ loaded q t ptr ∧ t.mem=rCopy q z s.mem ptr
      else Scratch.request t z.sp (z.sp+q.buf) (3*q.n) z.len ∧
        t.mem=(rCopy q z s.mem ptr).writeLE (z.sp-8) 8 0x20e618

local macro "mh_root " q:term " to " target:term " empty " bad:term : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨h5,h13,h12,h15⟩ cap p l rt d lo hi hw ha hr hb wd ne pos cut
  simp [$q:term,Nat.add_assoc] at pc cap p l rt d hi hw ha hr hb wd ne cut h15 ⊢
  janus64_run until [0x208a00,$target,$bad]
  all_goals
    by_cases test : z.len≤($q:term).n
    all_goals
      simp only [$q:term] at test
      first | (exfalso;omega) | (simp only [test,ite_true,ite_false];apply ReachesRet.done rfl)
  all_goals
    simp [holding,keep,outerRegs,Scratch.request,Method.args,loaded,rCopy,insert,place,
      Mgf.mark,Config.wide,$q:term,setRegF,h5,h13,h12,h15,Nat.add_assoc]
    all_goals repeat' apply And.intro
    all_goals first | rfl | bv_omega))

theorem root16 : Root c16 := by mh_root c16 to 0x2086bd empty 0x2086d3
theorem root24 : Root c24 := by mh_root c24 to 0x20e4ec empty 0x20e508
theorem root32 : Root c32 := by mh_root c32 to 0x214b92 empty 0x214bae
theorem rootStep (h : Real q) : Root q := by
  rcases h with rfl|rfl|rfl
  · exact root16
  · exact root24
  · exact root32

theorem reload (s : State) (z : Args) (ptr : Nat) (pc : s.rip=0x20e618#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : holding c24 z s)
    (p : s.mem.readLE (z.sp+56) 8=ptr) (l : s.mem.readLE (z.sp+64) 8=72)
    (hi : z.sp+368≤2^47) (hw : s.mem.accessible z.sp 368 true) :
    ReachesRet image 0x20e4ec s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ holding c24 z t ∧ loaded c24 t ptr ∧ t.mem=s.mem := by
  janus64_run until [0x20e4ec]
  all_goals
    obtain ⟨⟨h5,h13,h12,h15⟩,h14⟩ := g
    simp [holding,keep,outerRegs,loaded,setRegF,h5,h13,h12,h15,Config.wide,c24,h14 rfl]


end Sha.Message
end HarnessX86.Process
