import HarnessX86.SigCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Signing
open Arena
variable {s t u : State} {m m1 : Memory} {p : Spec.Params} {sk rand msg ctx sig : Bytes}
  {id par ret pc wrap after sp ptr cp pm n cap off len a : Nat}

/-- ABI at the tail call to slh_sign_internal. The only message derived
by the wrapper is 0 || |ctx| || ctx || M. Keys and additional randomness
are still read directly from the static input. -/
structure Input (s : State) (p : Spec.Params) (sp par ret ptr off : Nat)
    (sk rand data : Bytes) : Prop where
  low : bssEnd+240000≤sp
  high : sp+224<2^47
  align : sp%16=0
  stack : s.mem.accessible (sp-240000) (240000+224) true
  input : s.mem.accessible inputBase inputSize false
  shared : Shared s.mem off
  budget : off≤inputSize+2048
  params : Verify.Params s.mem par p
  r4 : s.regs 4=BitVec.ofNat 64 (sp-8)
  dst : s.regs 7=BitVec.ofNat 64 sp
  r6 : s.regs 6=BitVec.ofNat 64 par
  r2 : s.regs 2=BitVec.ofNat 64 ptr
  r1 : s.regs 1=BitVec.ofNat 64 data.length
  back : s.mem.readLE (sp-8) 8=ret
  narrow : ret<2^47
  key : outBytes s.mem Verify.seed (4*p.n)=sk
  nonce : outBytes s.mem (Verify.seed+4*p.n) p.n=rand
  bot : Arena.base≤ptr
  top : ptr+data.length≤Arena.base+off
  pos : 0<data.length
  val : outBytes s.mem ptr data.length=data

structure End (s : State) (sp : Nat) (sig : Bytes) : Prop where
  stack : s.regs 4=BitVec.ofNat 64 sp
  wr : s.mem.accessible (sp-16) 40 true
  pos : 0<sig.length
  value : ∃ ptr cap off, Vec s.mem sp ptr cap off sig ∧ Pool s.mem off

def Procedure (p : Spec.Params) (pc par : Nat) :=
  ∀ (s : State) (sp ret ptr off : Nat) (sk rand data : Bytes),
    s.rip=BitVec.ofNat 64 pc → Input s p sp par ret ptr off sk rand data →
    ReachesRet image (BitVec.ofNat 64 ret) s fun t => End t sp (Spec.slhSignInternal p data sk rand)

structure Wrapper (p : Spec.Params) (id pc par ret after : Nat) : Prop where
  constants : Verify.Constant par p
  start : Invoke id p.n ret after
  jump : Tail after par pc
  send : Send ret
  bound : id<12 ∧ ret<2^47 ∧ after<2^47
  cases : p.Valid

theorem Send.finish (c : Send ret) (e : End s sp sig) (pc : s.rip=BitVec.ofNat 64 ret)
    (lo : bssEnd+240000≤sp) (hi : sp+224<2^47) :
    Runs image s [] sig 0 := by
  obtain ⟨d,k,o,v,p⟩ := e.value
  have h := e.pos
  have fit := v.fits
  have b := v.right p (by omega)
  have : Arena.base+limit=cursor ∧ cursor≤bssEnd ∧ limit≤0x7ffff000 := by decide
  refine Process.via (c s sp d k sig.length pc e.stack (by omega) (by omega)
    (accessible_mono _ e.wr (by omega) (by omega)) v.head v.pointer v.len) ?_
  rintro t tp ⟨t4,t7,t6,mt⟩
  exact lastWrite t sp d sig.length sig tp t4 t7 t6 h (by omega) (by omega) (by omega)
    (by rw [mt];exact accessible_mono _ e.wr (by omega) (by omega)) (by omega) (by omega)
    (by rw [mt];exact p.rd b.1 (by omega)) (by rw [mt];exact v.value)

end Signing
end HarnessX86.Process
