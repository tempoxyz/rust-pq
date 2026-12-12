/- Single-step with the same fetch/decode/execute semantics as the primary
proof. The test's instruction PC is the actual address in the trap runner. -/
import ProofLib.Exec
import Cosim.Trace

open Arm64 Cosim

def checkArm : Check := fun word base pre post => do
  let prog := Program.ofWords pre.pc [word] (svc := noSyscalls)
  let data := Memory.ofFn pre.mem fun a =>
    if (a - base).toNat < arenaSize then some Perm.rw else none
  let (n,z,c,v) := pre.nzcv
  let state : State := {
    regs := ⟨fun i => pre.x i.toNat⟩, vregs := ⟨fun i => pre.q i.toNat⟩,
    sp := pre.sp, pc := pre.pc, pstate := ⟨n,z,c,v⟩, mem := prog.loadCode data }
  let some t := ProofLib.stepState prog state | throw "no step"
  unless t.status == .Running do throw s!"unexpected status {repr t.status}"
  let obs : Snapshot := {
    x := fun i => t.readReg64 (.gpr (BitVec.ofNat 5 i))
    sp := t.sp, pc := t.pc, nzcv := (t.pstate.n, t.pstate.z, t.pstate.c, t.pstate.v)
    q := fun i => t.readVReg128 (BitVec.ofNat 5 i), mem := t.mem.read8 }
  if let some err := mismatch base obs post then throw err

def main (args : List String) : IO UInt32 := verify "arm64-semantics" args checkArm
