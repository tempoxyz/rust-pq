/-
An exhaustive interface to the pinned SLH-DSA process. There are no
call-site, digest, dispatch or successful-verification premises here.
-/
import Harness.Main.Sign
import Harness.Main.SignSha2
import Harness.Main.Keygen
import Harness.Main.Keygen128s
import Harness.Main.KeygenSha2_128s
import Harness.Main.KeygenSha2_128f
import Harness.Main.Keygen192s
import Harness.Main.KeygenSha2_192s
import Harness.Main.Keygen192f
import Harness.Main.KeygenSha2_192f
import Harness.Main.Keygen256s
import Harness.Main.KeygenSha2_256s
import Harness.Main.Keygen256f
import Harness.Main.KeygenSha2_256f

open Arm64.Process

namespace Harness.Main

open Sign (Family Form setId)

abbrev paramsFor (g : Family) (f : Form) : Spec.Params :=
  match g with
  | .sha2 => Sign.Sha2Path.params f
  | .shake => Sign.params f

inductive Request where
  | keygen (seed prf pub : Spec.Bytes)
  | sign (sk rnd ctx msg : Spec.Bytes)
  | verify (pk sig ctx msg : Spec.Bytes)

/-- Protocol sizes only. In particular, a key or a signature need not be genuine. -/
def Request.fits (p : Spec.Params) : Request → Prop
  | .keygen a b c => a.length = p.n ∧ b.length = p.n ∧ c.length = p.n
  | .sign sk rnd ctx msg =>
      sk.length = 4*p.n ∧ rnd.length = p.n ∧ ctx.length < 256 ∧
      3 + 5*p.n + ctx.length + msg.length < 0x100000
  | .verify pk sig ctx msg =>
      pk.length = 2*p.n ∧ sig.length = p.sigBytes ∧ ctx.length < 256 ∧
      3 + 2*p.n + p.sigBytes + ctx.length + msg.length < 0x100000

def Request.encode (id : BitVec 8) : Request → Spec.Bytes
  | .keygen a b c => [0#8, id] ++ a ++ b ++ c
  | .sign sk rnd ctx msg => [1#8, id] ++ sk ++ rnd ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg
  | .verify pk sig ctx msg => [2#8, id] ++ pk ++ sig ++ [BitVec.ofNat 8 ctx.length] ++ ctx ++ msg

def Request.output (p : Spec.Params) : Request → Option Spec.Bytes
  | .keygen a b c =>
      let keys := Spec.slhKeygenInternal p a b c
      some (keys.1 ++ keys.2)
  | .sign sk rnd ctx msg => Spec.slhSign p msg ctx sk rnd
  | .verify pk sig ctx msg => some [if Spec.slhVerify p msg sig ctx pk then 1#8 else 0#8]

private theorem allKeygen (g : Family) (f : Form) :
    ElfCorrect Harness.elfBytes
      (fun i => i.Valid ∧ ∃ a b c : Spec.Bytes, a.length = (paramsFor g f).n ∧
        b.length = (paramsFor g f).n ∧ c.length = (paramsFor g f).n ∧
        i.stdin = [0#8,setId g f] ++ a ++ b ++ c)
      (fun i o => ∀ a b c : Spec.Bytes, a.length = (paramsFor g f).n →
        b.length = (paramsFor g f).n → c.length = (paramsFor g f).n →
        i.stdin = [0#8,setId g f] ++ a ++ b ++ c →
        o.stdout = (Spec.slhKeygenInternal (paramsFor g f) a b c).1 ++
          (Spec.slhKeygenInternal (paramsFor g f) a b c).2) := by
  cases g <;> cases f
  · exact keygen_correct_spec_sha2_128s
  · exact keygen_correct_spec_sha2_128f
  · exact keygen_correct_spec_sha2_192s
  · exact keygen_correct_spec_sha2_192f
  · exact keygen_correct_spec_sha2_256s
  · exact keygen_correct_spec_sha2_256f
  · exact keygen_correct_spec_128s
  · exact keygen_correct_spec
  · exact keygen_correct_spec_192s
  · exact keygen_correct_spec_192f
  · exact keygen_correct_spec_256s
  · exact keygen_correct_spec_256f

private theorem allVerify (g : Family) (f : Form) :
    ElfCorrect Harness.elfBytes
      (fun i => i.Valid ∧ ∃ pk sig ctx msg : Spec.Bytes, pk.length = 2*(paramsFor g f).n ∧
        sig.length = (paramsFor g f).sigBytes ∧ ctx.length < 256 ∧
        3 + 2*(paramsFor g f).n + (paramsFor g f).sigBytes + ctx.length + msg.length < 0x100000 ∧
        i.stdin = vIn (setId g f) pk sig ctx msg)
      (fun i o => ∀ pk sig ctx msg : Spec.Bytes, pk.length = 2*(paramsFor g f).n →
        sig.length = (paramsFor g f).sigBytes → ctx.length < 256 →
        i.stdin = vIn (setId g f) pk sig ctx msg →
        o.stdout = [vByte (Spec.slhVerify (paramsFor g f) msg sig ctx pk)]) := by
  cases g <;> cases f
  · exact verify_correct_spec_sha2_128s
  · exact verify_correct_spec_sha2_128f
  · exact verify_correct_spec_sha2_192s
  · exact verify_correct_spec_sha2_192f
  · exact verify_correct_spec_sha2_256s
  · exact verify_correct_spec_sha2_256f
  · exact verify_correct_spec_128s
  · exact verify_correct_spec_128f
  · exact verify_correct_spec_192s
  · exact verify_correct_spec_192f
  · exact verify_correct_spec_256s
  · exact verify_correct_spec_256f

private theorem allSign (g : Family) (f : Form) :
    ElfCorrect Harness.elfBytes (Sign.ProcessProof.Pre g f)
      (Sign.ProcessProof.Post g f (paramsFor g f)) := by
  cases g
  · exact Sign.Sha2Path.correct f
  · exact Sign.correct f (by
      cases f
      · exact Shake.Sign16.sign16_ok_128s
      · exact Shake.Sign16.sign16_ok_128f
      · exact Shake.Sign24.sign24_ok_192s
      · exact Shake.Sign24.sign24_ok_192f
      · exact Shake.Sign32.sign32_ok_256s
      · exact Shake.Sign32.sign32_ok_256f)

/-- For every family, parameter form and well-sized request: load the exact
ELF, run to normal exit zero without a signal, and print exactly the FIPS 205
answer. The default physical-memory assumption is the one in ElfCorrect. -/
theorem slh_dsa_correct (g : Family) (f : Form) (q : Request) (h : q.fits (paramsFor g f)) :
    ElfCorrect Harness.elfBytes
      (fun i => i.Valid ∧ i.stdin = q.encode (setId g f))
      (fun _ o => q.output (paramsFor g f) = some o.stdout) := by
  cases q with
  | keygen a b c =>
    obtain ⟨ha,hb,hc⟩ := h
    refine ElfRunsTo.mono (allKeygen g f) ?_ ?_ (fun _ _ _ h => h)
    · exact fun _ ⟨m,v,hi⟩ => ⟨m,v,a,b,c,ha,hb,hc,hi⟩
    · exact fun _ _ ⟨_,_,hi⟩ ⟨x,y,o⟩ => ⟨x,y,congrArg some (o a b c ha hb hc hi).symm⟩
  | sign sk rnd ctx msg =>
    obtain ⟨hs,hr,hc,hl⟩ := h
    have w : (paramsFor g f).n = Sign.nbytes f := by cases g <;> cases f <;> rfl
    have l : 3+5*(paramsFor g f).n = Sign.prefixLen f := by cases g <;> cases f <;> rfl
    rw [w] at hs hr
    rw [l] at hl
    refine ElfRunsTo.mono (allSign g f) ?_ ?_ (fun _ _ _ h => h)
    · exact fun _ ⟨m,v,hi⟩ => ⟨m,v,sk,rnd,ctx,msg,hs,hr,hc,hl,hi⟩
    · exact fun _ _ ⟨_,_,hi⟩ ⟨x,y,o⟩ => ⟨x,y,o sk rnd ctx msg hs hr hc hi⟩
  | verify pk sig ctx msg =>
    obtain ⟨hp,hs,hc,hl⟩ := h
    refine ElfRunsTo.mono (allVerify g f) ?_ ?_ (fun _ _ _ h => h)
    · exact fun _ ⟨m,v,hi⟩ => ⟨m,v,pk,sig,ctx,msg,hp,hs,hc,hl,hi⟩
    · exact fun _ _ ⟨_,_,hi⟩ ⟨x,y,o⟩ => ⟨x,y,congrArg some (o pk sig ctx msg hp hs hc hi).symm⟩

end Harness.Main
