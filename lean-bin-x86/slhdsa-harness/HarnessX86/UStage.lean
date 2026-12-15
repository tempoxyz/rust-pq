import HarnessX86.UAddress
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def Home (w : Format) (z : Args) (s t : State) :=
  if w.q.n=16 then
    t.regs 3=BitVec.ofNat 64 z.ctx
  else t.regs 3=BitVec.ofNat 64 z.dst ∧ t.regs 12=BitVec.ofNat 64 z.ctx ∧
       t.regs 5=s.regs 5 ∧ (w.q.n=24 → t.regs 13=s.regs 13)

def Inputs (w : Format) (z : Args) (t : State) :=
  if w.q.n=16 then t.regs 12=BitVec.ofNat 64 z.sk ∧ t.regs 13=BitVec.ofNat 64 z.addr
  else t.regs 14=BitVec.ofNat 64 z.sk ∧ t.regs 15=BitVec.ofNat 64 z.addr ∧ (w.q.n=32 → t.regs 13=0#64)

def Hold (w : Format) (z : Args) (s t : State) :=
  t.regs 4=BitVec.ofNat 64 z.sp ∧ Home w z s t ∧ (w.q.n=16 → t.mem.readLE (z.sp+40) 8=z.dst)

def Reading (w : Format) (z : Args) (t : State) :=
  if w.q.n=16 then t.regs 12=BitVec.ofNat 64 z.sk ∧ t.regs 1=0#64
  else if w.q.n=24 then t.regs 14=BitVec.ofNat 64 (z.sk+150) ∧ t.regs 0=70#64
  else t.regs 14=BitVec.ofNat 64 (z.sk+86) ∧ t.regs 13=0#64

theorem Home.pass (r : Home w z s t) (g : saved t u) : Home w z s u := by
  unfold Home at *
  rw [g.r3,g.r5,g.r12,g.r13];exact r

theorem Inputs.pass (r : Inputs w z t) (g : saved t u) : Inputs w z u := by
  unfold Inputs at *
  rw [g.r12,g.r13,g.r14,g.r15];exact r

def stackInit (w : Format) (z : Args) (s : State) :=
  let m := spill s (z.sp+w.localSz) w.push
  if w.q.n=16 then m.writeLE (z.sp+40) 8 z.dst else m

def Enter (w : Format) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 w.q.thash →
    s.regs 4=BitVec.ofNat 64 (z.sp+(w.frame-8)) → argRegs z s →
    0x227db0≤z.sp-8 → z.sp+w.frame≤2^47 → z.dst<2^47 →
    s.mem.accessible (z.sp-8) (w.frame+8) true → HasSet s.mem →
    ReachesRet image 0x205a10#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+w.r) ∧
      t.regs 6=0#64 ∧ t.regs 2=BitVec.ofNat 64 w.clr ∧
      t.mem=(stackInit w z s).writeLE (z.sp-8) 8 w.cleared ∧ Home w z s t ∧ Inputs w z t

macro "th_enter " u:term " keys " q:term " variant " c:term : tactic => `(tactic| (
  intro s z pc h4 r lo hi hd hw h
  obtain ⟨h7,h6,h2,h1⟩ := r
  obtain ⟨aa,av⟩ := h
  simp [Format.r,$u:term,$q:term] at pc h4 hi hw ⊢
  janus64_run until [0x205a10]
  simp [stackInit,Home,Inputs,Variant.n,$c:term,setRegF,h7,h6,h2,h1,Nat.mod_eq_of_lt (show z.dst<2^64 by omega)]
  all_goals repeat' first | constructor | bv_omega | rfl))

theorem start16 : Enter u16 := by th_enter u16 keys q16 variant Portable.b16
theorem start24 : Enter u24 := by th_enter u24 keys q24 variant Portable.b24
theorem start32 : Enter u32 := by th_enter u32 keys q32 variant Portable.b32
end Sha.Thash
end HarnessX86.Process
