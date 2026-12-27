import HarnessX86.LWalk
import HarnessX86.UWSem
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def signature (r : Shape) (z : Args) (m : Memory) := outBytes m z.sig (r.sigLen z)
def firstPart (r : Shape) (z : Args) (m : Memory) := (signature r z m).take (r.l*r.n)
def recoverWots (r : Shape) (z : Args) (m : Memory) (p : Spec.Params) (msg pk : Bytes) :=
  Spec.wotsPkFromSig p (firstPart r z m) msg pk z.address

theorem piece_eq (l : Layout r) (hp : Params p r) (hh : z.hp≤9) (hj : j<r.l) :
    Spec.block p (firstPart r z m) j=outBytes m (source r z j) r.n := by
  have h := (length_bounds l hh).2.2
  have b := Nat.mul_le_mul_right r.n (show j+1≤r.l from hj)
  rw [Nat.succ_mul] at b
  have n : p.n=r.n := hp.n
  rw [Spec.block,n,firstPart,signature,← out_take _ _ _ _ h,← out_drop _ _ _ _ (by omega),
    ← out_take _ _ _ _ (by omega)]
  rfl

theorem get_eq (l : Layout r) (hp : Params p r) (hh : z.hp≤9) (lp : pk.length=r.n)
    (lm : msg.length=r.n) (c : transformed r z m pk (Digits.digits msg)) :
    Spec.T p pk (Spec.wotsPkAdrs z.address) (Thash.values m (z.sp+r.buf) r.n 0 r.l)=
      recoverWots r z m p msg pk := by
  have sm : r.n≤32 := l.known.shape.small
  have n : p.n=r.n := hp.n
  have len : p.len=r.l := hp.len
  have dig := Digits.spec p hp.lg hp.one hp.two (by omega) msg (by omega)
  unfold recoverWots Spec.wotsPkFromSig
  simp only [dig,len,hp.w,Thash.values,Nat.zero_add,List.flatMap_def]
  apply congrArg (Spec.T p pk _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  have b := List.mem_range.mp hj
  have eq := c j b
  unfold here piece at eq
  have val : (outBytes m (source r z j) r.n).length=r.n := out_len ..
  have f := Digest.chain_len hp.family n sm lp val (Keys.wotsAddr z.address j)
      (Digits.digits msg)[j]! (15-(Digits.digits msg)[j]!)
  rw [out_take _ _ _ (64-22) (by omega),out_drop _ _ _ _ (by decide),eq,
    Digest.transformed hp.family n sm lp val,Digest.keepPayload _ f,piece_eq l hp hh b]
  rfl

end Sha.Recover
end HarnessX86.Process
