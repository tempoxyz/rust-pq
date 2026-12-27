import HarnessX86.UWEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Plus
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys Thash
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def pkPart (p : Spec.Params) (ad : Spec.Adrs) (pk sk : Bytes) (j : Nat) :=
  Spec.chain p (secret p ad pk sk j) 0 15 pk {ad with word2:=j}

def flat (p : Spec.Params) (w : Format) (ad : Spec.Adrs) (pk sk : Bytes) :=
  (List.range w.q.l).flatMap (pkPart p ad pk sk)

/-- The previous contents of ADRS.word3 are not an input to Algorithm 5. -/
theorem chain_word3 (p : Spec.Params) (pk msg : Bytes) (ad : Spec.Adrs) (n i k : Nat) :
    Spec.chain p msg i k pk {ad with word3:=n} = Spec.chain p msg i k pk ad := rfl

theorem assembled (hp : Params p w.q) (ad : Spec.Adrs) (pk sk : Bytes) :
    Spec.T p pk (Spec.wotsPkAdrs ad) (flat p w ad pk sk)=Spec.wotsPkGen p sk pk ad := by
  unfold Spec.wotsPkGen
  simp only [hp.len,hp.w]
  rfl

def Chained (w : Format) (z : Args) (m : Memory) (p : Spec.Params) (ad : Spec.Adrs) (pk sk : Bytes) :=
  ∀ j,j<w.q.l → outBytes m (z.sp+40+64*j) 64=
    Portable.transform (Seed.short pk w.q.n) w.q.n (content p w.q ad pk sk j) 0 15

theorem Chained.pass (c : Chained w z m p ad pk sk) (cap : w.q.l≤67)
    (f : MemFrame m m1 rs) (o : Outside (z.sp+40) 4288 rs) :
    Chained w z m1 p ad pk sk := by
  intro j hj
  rw [bytes_frame f _ _ (o.of_sub (by omega) (by omega)),c j hj]

theorem get_eq (h : Shape w.q) (hp : Params p w.q) (lp : pk.length=w.q.n) (ls : sk.length=w.q.n)
    (c : Chained w z m p ad pk sk) :
    Thash.get w (hashArgs z) m=flat p w ad pk sk := by
  unfold Thash.get flat values
  simp only [List.flatMap_def,hashArgs,Nat.zero_add]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  have t := c j (List.mem_range.mp hj)
  have l := secret_len h hp lp ls ad j
  have f := Digest.chain_len hp.family hp.n h.small lp l (wotsAddr ad j) 0 15
  have w32 := h.small
  rw [out_take _ _ _ (64-22) (by omega),out_drop _ _ _ _ (by decide),t,content,
    Digest.transformed hp.family hp.n h.small lp l,Nat.sub_zero,Digest.keepPayload _ f]
  unfold pkPart wotsAddr
  exact chain_word3 p pk _ {ad with word2:=j} 0 0 15

end Sha.Plus
end HarnessX86.Process
