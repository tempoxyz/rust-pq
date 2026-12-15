import HarnessX86.PInner
import HarnessX86.ESeed
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 320000
set_option maxRecDepth 16000

namespace Sha.Digest
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j stop start : Nat}

theorem tlen (a n : Nat) : (Spec.toByte a n).length=n := by simp [Spec.toByte]

theorem zero (n : Nat) : Spec.toByte 0 n=List.replicate n 0#8 := by
  apply List.ext_getElem
  · simp [tlen]
  · intro i h h'; simp [Spec.toByte]

/-- Compressed address with the hash/index field factored out. -/
def head (ad : Spec.Adrs) := Spec.toByte ad.layer 1 ++ Spec.toByte ad.tree 8 ++
  Spec.toByte ad.typ 1 ++ Spec.toByte ad.keypair 4 ++ Spec.toByte ad.word2 4

theorem compressed (ad : Spec.Adrs) : ad.compress=head ad ++ Spec.toByte ad.word3 4 := by rfl
theorem head_len (ad : Spec.Adrs) : (head ad).length=18 := by simp [head,tlen]
theorem comp_len (ad : Spec.Adrs) : ad.compress.length=22 := by rw [compressed,List.length_append,head_len,tlen]

namespace D32
open Spec.SHA256 (Word H0 blockAt pad compress)
variable {v : List Word}

def serialize (v : List Word) := v.flatMap (fun x => Spec.toByte x.toNat 4)
def run (v : List Word) (xs : Bytes) (i : Nat) :=
  (List.range i).foldl (fun u j => compress u (blockAt xs j)) v

theorem nilRun (v : List Word) (xs : Bytes) : run v xs 0=v := by rfl

theorem ser_len (v : List Word) : (serialize v).length=4*v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [serialize] at *;rw [ih,tlen];omega

theorem succ (v : List Word) (xs : Bytes) (i : Nat) : run v xs (i+1)=
    compress (run v xs i) (blockAt xs i) := by simp [run,List.range_succ,List.foldl_append]

theorem run_len (v : List Word) (xs : Bytes) (i : Nat) (hv : v.length=8) :
    (run v xs i).length=8 := by
  cases i with
  | zero => exact hv
  | succ i => rw [succ,W32.compress_size]

theorem first (hl : xs.length=64) (ys : Bytes) : blockAt (xs++ys) 0=xs := by
  simp only [blockAt,Nat.mul_zero,List.drop_zero]
  rw [← hl,List.take_left]

theorem advance (h : xs.length=64) (ys : Bytes) (i : Nat) :
    run v (xs++ys) (i+1)=run (compress v xs) ys i := by
  induction i with
  | zero => simp only [succ,first h,nilRun]
  | succ i ih =>
    rw [succ,ih,succ]
    unfold blockAt
    rw [Nat.mul_succ, Nat.add_comm (64*i), ← List.drop_drop,show (xs++ys).drop 64=ys by rw [← h,List.drop_left]]

def trailer (l : Nat) := [0x80#8] ++ List.replicate ((119-l%64)%64) 0#8 ++ Spec.toByte (8*l) 8
def final (xs : Bytes) := xs ++ trailer (64+xs.length)

theorem pad_eq (h : xs.length=64) (ys : Bytes) : Spec.SHA256.pad (xs++ys)=xs++final ys := by
  simp only [Spec.SHA256.pad,final,trailer,List.length_append,h,List.append_assoc]

theorem seeded (h : pk.length=n) (hn : n≤64) (ys : Bytes) :
    Spec.sha256 (pk ++ Spec.toByte 0 (64-n) ++ ys)=
      serialize (run (Seed.short pk n) (final ys) ((final ys).length/64)) := by
  rw [zero]
  have bl : (Seed.block pk 64 n).length=64 := by simp [Seed.block,h];omega
  change serialize (run H0 (Spec.SHA256.pad (Seed.block pk 64 n ++ ys))
    ((Spec.SHA256.pad (Seed.block pk 64 n ++ ys)).length/64))=_
  unfold Seed.short
  rw [pad_eq bl,List.length_append,bl,show (64+(final ys).length)/64=(final ys).length/64+1 by omega,advance bl]

theorem single (h : xs.length=64) : run v xs 1=compress v xs := by
  rw [show (1:Nat)=0+1 from rfl]
  simp only [succ,nilRun,blockAt,Nat.mul_zero,List.drop_zero,List.take_of_length_le (Nat.le_of_eq h)]

theorem final_len (xs : Bytes) (h : xs.length≤55) : (final xs).length=64 := by
  simp only [final,trailer,List.length_append,List.length_singleton,List.length_replicate,tlen]
  omega

end D32


namespace D64
open Spec.SHA512 (Word H0 blockAt pad compress)
variable {v : List Word}

def serialize (v : List Word) := v.flatMap (fun x => Spec.toByte x.toNat 8)
def run (v : List Word) (xs : Bytes) (i : Nat) :=
  (List.range i).foldl (fun u j => compress u (blockAt xs j)) v

theorem nilRun (v : List Word) (xs : Bytes) : run v xs 0=v := by rfl

theorem ser_len (v : List Word) : (serialize v).length=8*v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih => simp [serialize] at *;rw [ih,tlen];omega

theorem succ (v : List Word) (xs : Bytes) (i : Nat) : run v xs (i+1)=
    compress (run v xs i) (blockAt xs i) := by simp [run,List.range_succ,List.foldl_append]

theorem run_len (v : List Word) (xs : Bytes) (i : Nat) (hv : v.length=8) :
    (run v xs i).length=8 := by
  cases i with
  | zero => exact hv
  | succ i => rw [succ,W64.compress_size]

theorem first (hl : xs.length=128) (ys : Bytes) : blockAt (xs++ys) 0=xs := by
  simp only [blockAt,Nat.mul_zero,List.drop_zero]
  rw [← hl,List.take_left]

theorem advance (h : xs.length=128) (ys : Bytes) (i : Nat) :
    run v (xs++ys) (i+1)=run (compress v xs) ys i := by
  induction i with
  | zero => simp only [succ,first h,nilRun]
  | succ i ih =>
    rw [succ,ih,succ]
    unfold blockAt
    rw [Nat.mul_succ, Nat.add_comm (128*i), ← List.drop_drop,show (xs++ys).drop 128=ys by rw [← h,List.drop_left]]

def trailer (l : Nat) := [0x80#8] ++ List.replicate ((239-l%128)%128) 0#8 ++ Spec.toByte (8*l) 16
def final (xs : Bytes) := xs ++ trailer (128+xs.length)

theorem pad_eq (h : xs.length=128) (ys : Bytes) : Spec.SHA512.pad (xs++ys)=xs++final ys := by
  simp only [Spec.SHA512.pad,final,trailer,List.length_append,h,List.append_assoc]

theorem seeded (h : pk.length=n) (hn : n≤128) (ys : Bytes) :
    Spec.sha512 (pk ++ Spec.toByte 0 (128-n) ++ ys)=
      serialize (run (Seed.long pk n) (final ys) ((final ys).length/128)) := by
  rw [zero]
  have bl : (Seed.block pk 128 n).length=128 := by simp [Seed.block,h];omega
  change serialize (run H0 (Spec.SHA512.pad (Seed.block pk 128 n ++ ys))
    ((Spec.SHA512.pad (Seed.block pk 128 n ++ ys)).length/128))=_
  unfold Seed.long
  rw [pad_eq bl,List.length_append,bl,show (128+(final ys).length)/128=(final ys).length/128+1 by omega,advance bl]

theorem single (h : xs.length=128) : run v xs 1=compress v xs := by
  rw [show (1:Nat)=0+1 from rfl]
  simp only [succ,nilRun,blockAt,Nat.mul_zero,List.drop_zero,List.take_of_length_le (Nat.le_of_eq h)]

theorem final_len (xs : Bytes) (h : xs.length≤111) : (final xs).length=128 := by
  simp only [final,trailer,List.length_append,List.length_singleton,List.length_replicate,tlen]
  omega

end D64

end Sha.Digest
end HarnessX86.Process
