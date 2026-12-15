import HarnessX86.OConfig
import HarnessX86.QCell
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 220000
set_option maxRecDepth 16000

namespace Sha.Stream
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

theorem dropPlus (xs ys : Bytes) (h : k≤xs.length) : (xs++ys).drop k=xs.drop k++ys := by
  have a : (xs.take k).length=k := by simp [Nat.min_eq_left h]
  calc
    _ = (xs.take k++(xs.drop k++ys)).drop k := by rw [← List.append_assoc,List.take_append_drop]
    _ = _ := Digest.dropFrom a

theorem takePlus (xs ys : Bytes) (h : k≤xs.length) : (xs++ys).take k=xs.take k := by
  have a : (xs.take k).length=k := by simp [Nat.min_eq_left h]
  calc
    _ = (xs.take k++(xs.drop k++ys)).take k := by rw [← List.append_assoc,List.take_append_drop]
    _ = _ := Digest.takeFrom a

theorem atBlock (m : Memory) (a b i n : Nat) (h : b*i+b≤n) :
    outBytes m (a+b*i) b=((outBytes m a n).drop (b*i)).take b := by
  rw [out_take _ _ _ (n-b*i) (by omega),out_drop _ _ _ _ (by omega)]

namespace S32
open Spec.SHA256 (Word blockAt compress H0)
open Digest.D32 (run trailer serialize run_len succ nilRun ser_len)

def hash (v : List Word) (prev : Nat) (xs : Bytes) :=
  let bs := xs++trailer (prev+xs.length)
  serialize (run v bs (bs.length/64))

theorem size (v : List Word) (prev : Nat) (xs : Bytes) (h : v.length=8) :
    (hash v prev xs).length=32 := by
  simp only [hash,ser_len,run_len _ _ _ h]

theorem standard (xs : Bytes) : hash H0 0 xs=Spec.sha256 xs := by
  simp only [hash,Nat.zero_add,trailer,run,serialize,Spec.sha256,Spec.SHA256.pad,List.append_assoc]

theorem fromSeed (hp : pk.length=n) (hn : n≤64) (xs : Bytes) :
    hash (Seed.short pk n) 64 xs=
      Spec.sha256 (pk++Spec.toByte 0 (64-n)++xs) :=
  (Digest.D32.seeded hp hn xs).symm

theorem complete (v : List Word) (xs ys : Bytes) (k : Nat) (h : 64*k≤xs.length) :
    run v (xs++ys) k=run v xs k := by
  induction k with
  | zero => simp only [nilRun]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [succ,ih (by omega),succ]
    unfold blockAt
    rw [dropPlus _ _ (by omega),takePlus _ _ (by rw [List.length_drop];omega)]

theorem splitRun (v : List Word) (xs ys : Bytes) (k i : Nat) (h : 64*k≤xs.length) :
    run v (xs++ys) (k+i)=run (run v xs k) (xs.drop (64*k)++ys) i := by
  induction i with
  | zero => simp only [Nat.add_zero,nilRun,complete v xs ys k h]
  | succ i ih =>
    rw [← Nat.add_assoc,succ,ih,succ]
    unfold blockAt
    rw [Nat.mul_add,← List.drop_drop,dropPlus xs ys h]

theorem job (z : Tail.Job) (e : Tail.Space Tail.short z m)
    (k : Nat) (hk : z.used=64*k) (pv : z.prev%64=0) (v : List Word) :
    let ys := Tail.short.padded z (outBytes m z.endPtr z.rem)
    let xs := outBytes m z.a z.len
    serialize (run (run v xs k) ys (ys.length/64))=hash v z.prev xs := by
  intro ys xs
  have len : xs.length=z.len := out_len ..
  have l := e.countOk
  have r : z.rem<64 := e.diff
  have a : z.rem=(z.prev+xs.length)%64 := by
    rw [len,Nat.add_mod,pv,Nat.zero_add,Nat.mod_mod]
    unfold Tail.Job.rem at r ⊢
    omega
  have d : outBytes m z.endPtr z.rem=xs.drop (64*k) := by
    rw [← hk];exact out_drop _ _ _ _ l
  have piece : ys=xs.drop (64*k)++trailer (z.prev+xs.length) := by
    simp only [ys,Tail.Kind.padded,Tail.Kind.fill,Tail.Kind.zeros,Tail.Kind.gap,Tail.short,
      Tail.Job.bits,d,trailer,List.append_assoc,len,Nat.add_comm z.len z.prev]
    rw [len] at a
    rw [a]
  have total : (xs++trailer (z.prev+xs.length)).length=64*k+ys.length := by
    rw [piece,List.length_append,List.length_append,List.length_drop];omega
  simp only [hash]
  rw [total,Nat.mul_add_div (by decide : 64>0),splitRun v xs _ k _ (by omega),← piece]

end S32

namespace S64
open Spec.SHA512 (Word blockAt compress H0)
open Digest.D64 (run trailer serialize run_len succ nilRun ser_len)

def hash (v : List Word) (prev : Nat) (xs : Bytes) :=
  let bs := xs++trailer (prev+xs.length)
  serialize (run v bs (bs.length/128))

theorem size (v : List Word) (prev : Nat) (xs : Bytes) (h : v.length=8) :
    (hash v prev xs).length=64 := by
  simp only [hash,ser_len,run_len _ _ _ h]

theorem standard (xs : Bytes) : hash H0 0 xs=Spec.sha512 xs := by
  simp only [hash,Nat.zero_add,trailer,run,serialize,Spec.sha512,Spec.SHA512.pad,List.append_assoc]

theorem fromSeed (hp : pk.length=n) (hn : n≤128) (xs : Bytes) :
    hash (Seed.long pk n) 128 xs=
      Spec.sha512 (pk++Spec.toByte 0 (128-n)++xs) :=
  (Digest.D64.seeded hp hn xs).symm

theorem complete (v : List Word) (xs ys : Bytes) (k : Nat) (h : 128*k≤xs.length) :
    run v (xs++ys) k=run v xs k := by
  induction k with
  | zero => simp only [nilRun]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    rw [succ,ih (by omega),succ]
    unfold blockAt
    rw [dropPlus _ _ (by omega),takePlus _ _ (by rw [List.length_drop];omega)]

theorem splitRun (v : List Word) (xs ys : Bytes) (k i : Nat) (h : 128*k≤xs.length) :
    run v (xs++ys) (k+i)=run (run v xs k) (xs.drop (128*k)++ys) i := by
  induction i with
  | zero => simp only [Nat.add_zero,nilRun,complete v xs ys k h]
  | succ i ih =>
    rw [← Nat.add_assoc,succ,ih,succ]
    unfold blockAt
    rw [Nat.mul_add,← List.drop_drop,dropPlus xs ys h]

theorem job (z : Tail.Job) (e : Tail.Space Tail.long z m)
    (k : Nat) (hk : z.used=128*k) (pv : z.prev%128=0) (v : List Word) :
    let ys := Tail.long.padded z (outBytes m z.endPtr z.rem)
    let xs := outBytes m z.a z.len
    serialize (run (run v xs k) ys (ys.length/128))=hash v z.prev xs := by
  intro ys xs
  have len : xs.length=z.len := out_len ..
  have l := e.countOk
  have r : z.rem<128 := e.diff
  have a : z.rem=(z.prev+xs.length)%128 := by
    rw [len,Nat.add_mod,pv,Nat.zero_add,Nat.mod_mod]
    unfold Tail.Job.rem at r ⊢
    omega
  have d : outBytes m z.endPtr z.rem=xs.drop (128*k) := by
    rw [← hk];exact out_drop _ _ _ _ l
  have piece : ys=xs.drop (128*k)++trailer (z.prev+xs.length) := by
    simp only [ys,Tail.Kind.padded,Tail.Kind.fill,Tail.Kind.zeros,Tail.Kind.gap,Tail.long,
      Tail.Job.bits,d,trailer,List.append_assoc,len,Nat.add_comm z.len z.prev]
    rw [len] at a
    rw [a]
  have total : (xs++trailer (z.prev+xs.length)).length=128*k+ys.length := by
    rw [piece,List.length_append,List.length_append,List.length_drop];omega
  simp only [hash]
  rw [total,Nat.mul_add_div (by decide : 128>0),splitRun v xs _ k _ (by omega),← piece]

end S64


end Sha.Stream
end HarnessX86.Process
