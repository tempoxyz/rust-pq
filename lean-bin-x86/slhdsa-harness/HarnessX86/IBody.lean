import HarnessX86.UAddress
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}

def blend (x y : Span) := x.get 14 2+65536*y.get 0 2
def ending (y : Span) := y.get 14 2+65536*128

theorem blend_lt (x y : Span) : blend x y<2^32 := by
  unfold blend;have := x.bound2 14;have := y.bound2 0;omega

theorem ending_lt (y : Span) : ending y<2^32 := by
  unfold ending;have := y.bound2 14;omega

def final8 := [0#8,0#8,0#8,0#8,0#8,0#8,3#8,176#8]

def stream (b x y : Span) :=
  b.part 0 4 ++ b.part 4 4 ++ b.part 8 16 ++
  x.part 2 4 ++ x.part 6 4 ++ x.part 10 4 ++ leBytes (blend x y) 4 ++
  y.part 2 4 ++ y.part 6 4 ++ y.part 10 4 ++ leBytes (ending y) 4 ++ final8

theorem reshape (b x y : Span) (pre : b.part 0 24=ad.compress ++ x.part 0 2) :
    stream b x y = Digest.cell ad 32 (x.value 16 ++ y.value 16) := by
  have head := pre
  rw [b.join 0 8 16,b.join 0 4 4] at head
  have segment (z : Span) :
      z.value 16=z.part 0 2 ++ z.part 2 4 ++ z.part 6 4 ++ z.part 10 4 ++ z.part 14 2 := by
    rw [Span.value,z.join 0 14 2,z.join 0 10 4,z.join 0 6 4,z.join 0 2 4]
  have tail : Digest.pad 32=leBytes 128 2++final8 := by decide +kernel
  rw [stream,head,blend,ending,Portable.lePair _ _ (x.bound2 _) (y.bound2 _),
    Portable.lePair _ _ (y.bound2 _) (by decide),Digest.cell,tail,segment x,segment y]
  simp only [Span.bytes,List.append_assoc]

def between (ad : Spec.Adrs) (xs ys : Bytes) := Digest.cell ad 32 (xs++ys)

theorem spec (hf : p.family=.sha2) (hn : p.n=16) (hp : pk.length=16)
    (lx : xs.length=16) (ly : ys.length=16) (ad : Spec.Adrs) :
    Spec.H p pk ad (xs++ys) =
      (Portable.hash (compress (Seed.short pk 16) (between ad xs ys))).take 16 := by
  have eq : (ad.compress++(xs++ys)).length=54 := by simp [Digest.comp_len,lx,ly]
  have hl := Digest.D32.final_len _ (by omega : (ad.compress++(xs++ys)).length≤55)
  have z : Digest.D32.final (ad.compress++(xs++ys))=between ad xs ys := by
    rw [Digest.D32.final,eq]; rfl
  rw [Spec.H,hf]
  simp only [hn,ite_true]
  rw [List.append_assoc _ ad.compress (xs++ys),Digest.D32.seeded hp (by decide), hl,
    show 64/64=1 by decide,Digest.D32.single hl,z]
  rfl

end Sha.SmallPair
end HarnessX86.Process
