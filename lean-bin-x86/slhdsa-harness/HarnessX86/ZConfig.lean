import HarnessX86.SignBody
import HarnessX86.StackFeed
import HarnessX86.HMsg
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg

/-- Three copies of the inlined SHAKE PRF_msg in Algorithm 19.
The second byte loop counts from -n to zero, with the effective
address wrapping into the add-randomness field of the static input. -/
structure Z where
  h : SignHT.H
  n : Nat
  acc : Nat
  key : Nat
  aa : Nat
  neg : Nat
  negEnd : Nat
  first : Nat
  msg : Nat
  clone : Nat
  reset : Nat
  back : Nat
  pad : Nat
  perm : Nat
  rRead : Nat
  hm : Nat
  outreg : Nat

abbrev z16 : Z := ⟨SignHT.h16,16,512,768,160,0x219175,0x2191d3,0x2190f9,0x2193ac,0x2191dc,0x2193f6,0x2191f7,0x2191f7,0x219243,0x2192e6,0x219315,13⟩
abbrev z24 : Z := ⟨SignHT.h24,24,512,816,224,0x21cc15,0x21cc73,0x21cb99,0x21ce3c,0x21cc7c,0x21ce86,0x21cc97,0x21ccae,0x21ccf5,0x21cd52,0x21cda4,0⟩
abbrev z32 : Z := ⟨SignHT.h32,32,544,944,208,0x220515,0x220573,0x220499,0x22073c,0x22057c,0x220786,0x220597,0x2205aa,0x2205f1,0x220652,0x2206a4,5⟩
abbrev Z.s (v : Z) := v.h.s
abbrev Z.nonce (v : Z) := Verify.seed+4*v.n
abbrev Z.stage (v : Z) := if v.n=16 then v.s.r else 144
abbrev Z.secret (v : Z) := ByteLoop.mk v.first (v.first-9) (v.neg-30) 12 4 v.key v.acc v.n
abbrev Z.source (v : Z) (len : Nat) := ByteLoop.mk v.msg (v.msg-12) v.clone 12 14 0 v.acc len
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

structure Layout (v : Z) : Prop where
  sizes : v.n=v.s.n ∧ v.n=v.h.n ∧ 16≤v.n ∧ v.n≤32 ∧ v.n=v.s.v.h.n
  addresses : v.back<2^47 ∧ v.perm<2^47 ∧ v.hm<2^47
  key : v.acc+208≤v.key ∧ v.key+v.n≤v.s.save
  aa : v.aa+208≤v.acc ∧ v.stage+v.n≤v.aa
  input : Verify.seed+5*v.n≤bssEnd
  stack : v.s.sk+v.n≤v.s.save ∧ v.s.par+8≤v.s.save ∧ v.s.r+v.n≤v.s.save ∧
    v.s.out+8≤v.s.save ∧ v.s.ho+24≤v.s.save
  opt : v.n=16 ∨ v.n=24 ∨ v.n=32

theorem layout16 : Layout z16 := by constructor <;> decide
theorem layout24 : Layout z24 := by constructor <;> decide
theorem layout32 : Layout z32 := by constructor <;> decide

end PrfMsg
end HarnessX86.Process
