import HarnessX86.MHPlace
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

def Request (q : Config) (inner : Bool) :=
  ∀ (s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 (q.reqPC inner) →
    s.regs 4=BitVec.ofNat 64 z.sp → armed q z inner s →
    s.mem.readLE (q.hdr z.sp inner) 8=q.n →
    s.mem.readLE (q.hdr z.sp inner+8) 8=ptr → s.mem.readLE (q.hdr z.sp inner+16) 8=0 →
    8≤z.sp → z.sp+q.frame≤2^47 → s.mem.accessible (z.sp-8) (8+q.frame) true →
    z.a+q.n≤2^47 → s.mem.accessible z.a q.n false →
    ptr+q.n≤z.sp-8 → s.mem.accessible ptr q.n true → (z.a+q.n≤ptr ∨ ptr+q.n≤z.a) →
    ReachesRet image 0x208a00 s fun t =>
      across q z inner t ∧ Scratch.request t z.sp (q.hdr z.sp inner) q.n q.n ∧
      t.mem=(insert q s.mem (q.hdr z.sp inner) ptr 0 z.a).writeLE (z.sp-8) 8 (q.twoPC inner)

local macro "mh_first " q:term : tactic => `(tactic| (
  rintro s z ptr pc h4 ⟨⟨h3,h14,h5,h13⟩,keep⟩ cap p l lo hi hw ha hr hb wd ne
  simp [$q:term,Config.reqPC,Config.hdr,Nat.add_assoc,outerRegs] at pc cap p l hi hw ha hr hb wd ne keep
  janus64_run until [0x208a00]
  all_goals
    simp [across,outerRegs,Scratch.request,Config.hdr,Config.twoPC,Method.args,insert,place,
      Mgf.mark,$q:term,setRegF,h14,h3,h5,h13,keep] <;> first | rfl | bv_omega))

theorem request16O : Request c16 false := by mh_first c16
theorem request16S : Request c16 true := by mh_first c16
theorem request24O : Request c24 false := by mh_first c24
theorem request24S : Request c24 true := by mh_first c24
theorem request32O : Request c32 false := by mh_first c32
theorem request32S : Request c32 true := by mh_first c32

theorem ask (h : Real q) (inner : Bool) : Request q inner := by
  rcases h with rfl|rfl|rfl <;> cases inner
  · exact request16O
  · exact request16S
  · exact request24O
  · exact request24S
  · exact request32O
  · exact request32S


end Sha.Message
end HarnessX86.Process
