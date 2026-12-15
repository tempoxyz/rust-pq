import HarnessX86.URelay
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run)
variable {v : List Word} {o target : Nat}
open Digest.D64 (serialize ser_len)

def wordBE (v : List Word) (i : Nat) := revBytesNat 8 v[i]!.toNat

theorem wordBE_lt (v : List Word) (i : Nat) : wordBE v i < 2^64 := rev_bound _ _

theorem ser_len (v : List Word) : (serialize v).length=8*v.length := by
  induction v with
  | nil => rfl
  | cons w l ih =>
    change (Spec.toByte w.toNat 8 ++ serialize l).length=_
    rw [List.length_append,ih,List.length_cons,Nat.mul_succ]
    simp [Spec.toByte,Nat.add_comm]

theorem hash_prefix (v : List Word) (i : Nat) (h : i<v.length) :
    (serialize v).take (8*(i+1))=(serialize v).take (8*i)++leBytes (wordBE v i) 8 := by
  have eq : v=v.take i ++ v[i]! :: v.drop (i+1) := by
    rw [getElem!_pos v i h,← List.drop_eq_getElem_cons h,List.take_append_drop]
  have e := congrArg serialize eq
  rw [show serialize (v.take i ++ v[i]! :: v.drop (i+1)) =
      serialize (v.take i)++(Spec.toByte v[i]!.toNat 8++serialize (v.drop (i+1))) by simp [serialize]] at e
  have hi : (serialize (v.take i)).length=8*i := by rw [ser_len,List.length_take,Nat.min_eq_left (by omega)]
  have hx : (serialize (v.take i)++Spec.toByte v[i]!.toNat 8).length=8*(i+1) := by
    rw [List.length_append,hi,Nat.mul_succ];simp [Spec.toByte]
  rw [e,← hi,List.take_left,← List.append_assoc,← hx,List.take_left,wordBE,leBytes_rev]

def emit (m : Memory) (p : Nat) (v : List Word) : Nat → Memory
  | 0 => m
  | j+1 => (emit m p v j).writeLE (p+8*j) 8 (wordBE v j)

theorem emit_frame (m : Memory) (p : Nat) (v : List Word) (k : Nat) :
    MemFrame m (emit m p v k) [(p,p+8*k)] := by
  induction k with
  | zero => exact MemFrame.refl _ _
  | succ k ih =>
    rw [emit]
    exact memFrame_write_in (ih.mono (by simp;intros;omega)) _ _ _ (by simp;intros;omega)

theorem emit_out (m : Memory) (p : Nat) (v : List Word) (k : Nat) (h : k≤v.length) :
    outBytes (emit m p v k) p (8*k) = (serialize v).take (8*k) := by
  induction k with
  | zero => simp [outBytes]
  | succ k ih =>
    rw [hash_prefix _ _ h,Nat.mul_succ,out_join,emit,out_store,
      out_stable _ _ _ _ _ _ (by omega),ih (by omega)]



theorem finish24 (s : State) (sp d : Nat) (pc : s.rip=0x2115c3#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h3 : s.regs 3=BitVec.ofNat 64 d)
    (hs : sp+64≤2^47) (hd : d+24≤2^47) (hr : s.mem.accessible sp 64 true)
    (hw : s.mem.accessible d 24 true) (bv : Bank s.mem sp v) (hv : v.length=8) :
    ReachesRet image 0x2115e5 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+24)] ∧ outBytes t.mem d 24=(serialize v).take 24 := by
  have raw : ReachesRet image 0x2115e5 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      t.mem=emit s.mem d v 3 := by
    janus64_run until [0x2115e5]
    have b0 : s.mem.readLE (sp+0) 8=v[0]!.toNat := bv 0 (by omega)
    have b1 : s.mem.readLE (sp+8) 8=v[1]!.toNat := bv 1 (by omega)
    have b2 : s.mem.readLE (sp+16) 8=v[2]!.toNat := bv 2 (by omega)
    rw [Nat.add_zero] at b0
    simp only [b0,b1,b2]
    try rfl
  refine raw.mono ?_
  rintro t ⟨t4,t5,t13,mt⟩
  rw [mt]
  exact ⟨t4,t5,t13,emit_frame _ _ _ 3,emit_out _ _ _ 3 (by omega)⟩


theorem finish32 (s : State) (sp d : Nat) (pc : s.rip=0x217fe9#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h3 : s.regs 3=BitVec.ofNat 64 d)
    (hs : sp+64≤2^47) (hd : d+32≤2^47) (hr : s.mem.accessible sp 64 true)
    (hw : s.mem.accessible d 32 true) (bv : Bank s.mem sp v) (hv : v.length=8) :
    ReachesRet image 0x218017 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      MemFrame s.mem t.mem [(d,d+32)] ∧ outBytes t.mem d 32=(serialize v).take 32 := by
  have raw : ReachesRet image 0x218017 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      t.mem=emit s.mem d v 4 := by
    janus64_run until [0x218017]
    have b0 : s.mem.readLE (sp+0) 8=v[0]!.toNat := bv 0 (by omega)
    have b1 : s.mem.readLE (sp+8) 8=v[1]!.toNat := bv 1 (by omega)
    have b2 : s.mem.readLE (sp+16) 8=v[2]!.toNat := bv 2 (by omega)
    have b3 : s.mem.readLE (sp+24) 8=v[3]!.toNat := bv 3 (by omega)
    rw [Nat.add_zero] at b0
    simp only [b0,b1,b2,b3]
    try rfl
  refine raw.mono ?_
  rintro t ⟨t4,t5,t13,mt⟩
  rw [mt]
  exact ⟨t4,t5,t13,emit_frame _ _ _ 4,emit_out _ _ _ 4 (by omega)⟩

end Sha.Thash
end HarnessX86.Process
