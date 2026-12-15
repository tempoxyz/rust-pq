import HarnessX86.DSites1
import HarnessX86.DSites2
import HarnessX86.DSites3
import HarnessX86.DSites4
import HarnessX86.DSites5
import HarnessX86.DSites6
import HarnessX86.DRSites1
import HarnessX86.DRSites2
import HarnessX86.DRSites3
import HarnessX86.DRSites4
import HarnessX86.DRSites5
import HarnessX86.DRSites6
import HarnessX86.DRSites7
import HarnessX86.DRSites8
import HarnessX86.DRoundLoop
import HarnessX86.DScheduleLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

/-- All linked copies, including the compiler-inlined variants. Each
Step or Body determines a single iteration, including the loop branch;
Step.correct and Body.correct lift it to the complete SHA-2 loop. -/
theorem allLoops :
    W32.Step sch206030 ∧
    W32.Step sch207570 ∧
    W32.Step sch207ac0 ∧
    W32.Step sch207de0 ∧
    W32.Step sch208010 ∧
    W32.Step sch2083c0 ∧
    W32.Step sch20a750 ∧
    W32.Step sch20b260 ∧
    W32.Step sch20b590 ∧
    W32.Step sch20dc70 ∧
    W64.Step sch20f130 ∧
    W32.Step sch210b30 ∧
    W64.Step sch211800 ∧
    W64.Step sch2125d0 ∧
    W32.Step sch2142f0 ∧
    W32.Step sch214dd0 ∧
    W64.Step sch215810 ∧
    W32.Step sch2172c0 ∧
    W64.Step sch218930 ∧
    W32.Step sch218c20 ∧
    W32.Step sch225922 ∧
    W32.Step sch20e720 ∧
    W32.Body rd2060c0 ∧
    W32.Body rd2075f0 ∧
    W32.Body rd207b50 ∧
    W32.Body rd207e70 ∧
    W32.Body rd2080c0 ∧
    W32.Body rd208440 ∧
    W32.Body rd20a7e0 ∧
    W32.Body rd20afc0 ∧
    W32.Body rd20b2e0 ∧
    W32.Body rd20b8d0 ∧
    W32.Body rd20bae0 ∧
    W32.Body rd20dd00 ∧
    W32.Body rd20e7a0 ∧
    W64.Body rd20f1f0 ∧
    W32.Body rd210bc0 ∧
    W64.Body rd2118c0 ∧
    W64.Body rd212690 ∧
    W32.Body rd214380 ∧
    W32.Body rd214e50 ∧
    W64.Body rd2158d0 ∧
    W32.Body rd217350 ∧
    W64.Body rd2189e0 ∧
    W32.Body rd218cb0 ∧
    W32.Body rd2259a9 :=
  ⟨step206030,
   step207570,
   step207ac0,
   step207de0,
   step208010,
   step2083c0,
   step20a750,
   step20b260,
   step20b590,
   step20dc70,
   step20f130,
   step210b30,
   step211800,
   step2125d0,
   step2142f0,
   step214dd0,
   step215810,
   step2172c0,
   step218930,
   step218c20,
   step225922,
   step20e720,
   round2060c0,
   round2075f0,
   round207b50,
   round207e70,
   round2080c0,
   round208440,
   round20a7e0,
   round20afc0,
   round20b2e0,
   round20b8d0,
   round20bae0,
   round20dd00,
   round20e7a0,
   round20f1f0,
   round210bc0,
   round2118c0,
   round212690,
   round214380,
   round214e50,
   round2158d0,
   round217350,
   round2189e0,
   round218cb0,
   round2259a9⟩

end Sha
end HarnessX86.Process
