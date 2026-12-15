import HarnessX86.SigContext
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


/-- Algorithm 22: all secret keys and additional randomness with the wire
lengths, not just keys produced by key generation. -/
def SignCorrect (id : Nat) (p : Spec.Params) : Prop :=
  ∀ (sk rand ctx msg : Bytes), sk.length=4*p.n → rand.length=p.n → ctx.length<256 →
    3+4*p.n+p.n+ctx.length+msg.length<inputSize →
    ∃ sig, Spec.slhSign p msg ctx sk rand=some sig ∧
      ElfCorrect (1 :: BitVec.ofNat 8 id :: Wire.encode sk rand ctx msg) sig 0

namespace Signing
open Arena
variable {s t u : State} {m m1 : Memory} {p : Spec.Params} {sk rand msg ctx sig : Bytes}
  {id par ret pc wrap after sp ptr cp pm n cap off len a : Nat}

theorem Wrapper.elf (c : Wrapper p id pc par ret after) (proc : Procedure p pc par) :
    SignCorrect id p := by
  intro sk rand ctx msg hsk hr hc hi
  refine ⟨Spec.slhSignInternal p (Spec.withContext msg ctx) sk rand,?_,?_⟩
  · rw [Spec.slhSign,ite_eq_right (by omega)]
  intro b hb
  have i := c.bound.1
  have sz := Wire.size sk rand ctx msg hsk hr
  have index : (BitVec.ofNat 8 id).toNat=id := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine dispatch b hb 1 (BitVec.ofNat 8 id) (Wire.encode sk rand ctx msg) _ 0
    (by rw [sz];exact hi) (by rw [index];exact i) ?_
  intro s h
  obtain ⟨sp,h4,lo,top,al,wr,rd⟩ := Wire.stack hb h
  have inp := Wire.payload h hsk hr hc hi
  have par0 := Verify.paramsAt h c.constants
  refine Process.via (c.run lo top al wr rd h.shared par0 inp (by rw [← index];exact h.pc)
    h.opReg (by rw [h.count,sz]) h4 hc hi) ?_
  rintro t tp ⟨ptr,off,e⟩
  refine Process.via (proc t sp ret ptr off sk rand (Spec.withContext msg ctx) tp e) ?_
  intro u up endState
  exact c.send.finish endState up lo top

end Signing
end HarnessX86.Process
