import HarnessX86.ZInternal
import HarnessX86.ZProfiles
import HarnessX86.SigSpec
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

variable {data : Bytes}

theorem Signer.procedure (c : Signer v p) (par : Nat)
    (small : v.s.frame≤2048) (al : v.s.frame%16=0) : Signing.Procedure p v.s.entry par := by
  intro s sp ret ptr off sk rand data pc h
  have pr := c.parser.profile
  have w := pr.width.trans c.entry.equal
  have lo := h.low
  have hi := h.high
  have align := h.align
  let sp0 := sp-v.s.frame
  have eq : sp0+v.s.frame=sp := Nat.sub_add_cancel (by omega)
  have fr : v.s.frame=v.s.save+56 := rfl
  have space : SignF.Space v.s sp0 s.mem :=
    ⟨by omega,by omega,by omega,accessible_mono _ h.stack (by omega) (by omega),h.shared.const⟩
  have e : Room v sp0 sp ret s.mem :=
    ⟨space,by omega,by omega,accessible_mono _ h.stack (by omega) (by omega),
      accessible_mono _ h.stack (by omega) (by omega),h.input,by rw [eq];exact h.back,h.narrow⟩
  have start : Entry v s sp0 par sp ptr data.length :=
    ⟨by rw [eq];exact h.r4,h.dst,h.r6,h.r2,h.r1⟩
  have budget : off+971000≤limit := by
    have z := h.budget
    unfold inputSize at z;unfold limit;omega
  refine (c.correct e h.shared h.params pc start h.bot h.top h.pos budget).mono ?_
  rintro t ⟨t4,_,f,hdr⟩
  have key := h.key
  have nonce := h.nonce
  rw [w] at key nonce
  rw [signature,Z.nonce,key,nonce,h.val] at hdr
  rw [eq] at t4
  refine ⟨t4,(f.accessible _ _ _).trans (accessible_mono _ h.stack (by omega) (by omega)),?_,hdr.buffer⟩
  have := pr.valid.n_cases
  simp only [Spec.slhSignInternal,List.length_append,Spec.PRFmsg,pr.family,Spec.shake256_length]
  omega

theorem signer16s : Signer z16 Spec.shake_128s :=
  ⟨engine16,parser16s,execute16,SignHT.body16⟩
theorem signer16f : Signer z16 Spec.shake_128f :=
  ⟨engine16,parser16f,execute16,SignHT.body16⟩
theorem signer24s : Signer z24 Spec.shake_192s :=
  ⟨engine24,parser24s,execute24,SignHT.body24⟩
theorem signer24f : Signer z24 Spec.shake_192f :=
  ⟨engine24,parser24f,execute24,SignHT.body24⟩
theorem signer32s : Signer z32 Spec.shake_256s :=
  ⟨engine32,parser32s,execute32,SignHT.body32⟩
theorem signer32f : Signer z32 Spec.shake_256f :=
  ⟨engine32,parser32f,execute32,SignHT.body32⟩
end PrfMsg
end HarnessX86.Process
