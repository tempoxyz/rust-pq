/- Consume exactly the same native snapshots as the arm64-semantics runner.
Check the hand and Sail outcomes separately, including every byte of the arena. -/
import Bridge.ConfigCheck
import Cosim.Trace

open Cosim

def checkModel (cfg : Bridge.St) (sailMode : Bool) : Check := fun word base pre post => do
  let (n,z,c,v) := pre.nzcv
  let s : RpqBinary.S := { r := pre.x, sp := pre.sp, pc := pre.pc, n, z, c, v,
                            q := pre.q, mem := pre.mem }
  if !sailMode then
    let some i := RpqBinary.decode word | throw "hand model: no decode"
    let some t := RpqBinary.exec i s | throw "hand model: unexpected fault"
    let obs : Snapshot := { x := t.r, sp := t.sp, pc := t.pc, nzcv := (t.n,t.z,t.c,t.v),
                            q := t.q, mem := t.mem }
    if let some err := mismatch base obs post then throw ("hand model: " ++ err)
    return ()
  -- Populate the whole RAM window before the step, as required by StepSimM.
  -- The random differential suite separately exercises lazy memory.
  let mut ram := cfg.mem
  for i in [0:arenaSize] do
    ram := ram.insert (base.toNat + i) (pre.mem (base + BitVec.ofNat 64 i))
  let (o, st, filled) ← (Bridge.runStep {cfg with mem := ram} s word).mapError
    fun e => "Sail fault: " ++ e
  unless filled.isEmpty && st.mem.size == arenaSize do throw "Sail access outside arena"
  for i in [0:arenaSize] do
    if (st.mem[base.toNat + i]?).isNone then throw "missing Sail byte"
  let sail : Snapshot := {
    x := fun j => o.r[j]!, sp := o.sp, pc := o.pc, nzcv := o.nzcv,
    q := fun j => o.q[j]!, mem := fun a => (st.mem[a.toNat]?).getD (pre.mem a) }
  if let some err := mismatch base sail post then throw ("Sail: " ++ err)

def main (args : List String) : IO UInt32 := do
  let .ok cfg := Bridge.configured | throw (IO.userError "Sail configuration failed")
  unless Bridge.configOk cfg do throw (IO.userError "unexpected system registers")
  if cfg.mem.size != 0 then throw (IO.userError "expected empty start memory")
  match args with
  | "rpq" :: rest => verify "RpqBinary" rest (checkModel cfg false)
  | "sail" :: rest => verify "Sail" rest (checkModel cfg true)
  | _ => throw (IO.userError "expected rpq|sail trace count")
