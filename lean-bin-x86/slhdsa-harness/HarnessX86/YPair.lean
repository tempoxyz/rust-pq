import HarnessX86.YMerge
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

open Digest.D64 (serialize final)

def group (ad : Spec.Adrs) (xs ys : Bytes) := final (ad.compress++(xs++ys))
theorem group_spec (hf : p.family=.sha2) (hn : p.n=n) (ne : n≠16) (sz : n≤32)
    (hp : pk.length=n) (lx : xs.length=n) (ly : ys.length=n) (ad : Spec.Adrs) :
    Spec.H p pk ad (xs++ys) =
      (serialize (Spec.SHA512.compress (Seed.long pk n) (group ad xs ys))).take n := by
  have len := Digest.D64.final_len (ad.compress++(xs++ys)) (by simp [Digest.comp_len,lx,ly];omega)
  rw [Spec.H,hf]
  simp only [hn,ite_eq_right ne]
  rw [List.append_assoc _ ad.compress (xs++ys),Digest.D64.seeded hp (by omega),
    len,show 128/128=1 by decide,Digest.D64.single len]
  rfl

def parentBytes (m : Memory) (z : Args) (i h : Nat) :=
  let m := m.writeLE (z.sp+24) 1 (z.layer%256)
  let m := m.writeLE (z.sp+25) 8 (revBytesNat 8 z.tree)
  let m := m.writeLE (z.sp+33) 1 2
  let m := m.writeLE (z.sp+34) 4 0
  let m := m.writeLE (z.sp+38) 4 (revBytesNat 4 (h+1))
  m.writeLE (z.sp+42) 4 (revBytesNat 4 i)

theorem parent_ok (m : Memory) (z : Args) (i h : Nat) :
    MemFrame m (parentBytes m z i h) [(z.sp+24,z.sp+46)] ∧
    outBytes (parentBytes m z i h) (z.sp+24) 22=(parentAddress z i h).compress := by
  unfold parentBytes
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  rw [out_join _ (z.sp+24) 18 4,out_join _ (z.sp+24) 14 4,out_join _ (z.sp+24) 10 4,
    out_join _ (z.sp+24) 9 1,out_join _ (z.sp+24) 1 8]
  simp (disch := omega) only [Nat.add_assoc,Nat.reduceAdd,out_stable,out_store,leBytes_rev]
  rw [Keys.one_byte,show leBytes 2 1=Spec.toByte 2 1 by decide +kernel,
    show leBytes 0 4=Spec.toByte 0 4 by decide +kernel,Digest.compressed]
  rfl

def zero24 (m : Memory) (sp : Nat) :=
  let m := m.writeLE (sp+127) 16 0
  let m := m.writeLE (sp+111) 16 0
  let m := m.writeLE (sp+95) 16 0
  m.writeLE (sp+142) 8 0

def parent24 (m : Memory) (z : Args) (i h : Nat) :=
  let m := parentBytes (zero24 m z.sp) z i h
  let m := m.writeLE (z.sp+94) 1 128
  m.writeLE (z.sp+150) 2 0x3006

theorem construct24 (m : Memory) (z : Args) (i h : Nat) :
    MemFrame m (parent24 m z i h) [(z.sp+24,z.sp+152)] ∧
    outBytes (parent24 m z i h) (z.sp+24) 128 =
      group (parentAddress z i h) (outBytes m (z.sp+46) 24) (outBytes m (z.sp+70) 24) := by
  have f : MemFrame m (zero24 m z.sp) [(z.sp+95,z.sp+150)] := by
    unfold zero24
    iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  obtain ⟨g,b⟩ := parent_ok (zero24 m z.sp) z i h
  unfold parent24
  constructor
  · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact f.trans g (by simp;intros;omega)
  have tail : Digest.D64.trailer (128+(22+(24+24)))=
    leBytes 128 1 ++ leBytes 0 16 ++ leBytes 0 16 ++ leBytes 0 15 ++ leBytes 0 8 ++ leBytes 0x3006 2 := by decide +kernel
  simp only [group,final,List.length_append,Digest.comp_len,out_len,tail]
  rw [out_join _ (z.sp+24) 126 2]
  rw [out_join _ (z.sp+24) 118 8]
  rw [out_join _ (z.sp+24) 103 15]
  rw [out_join _ (z.sp+24) 87 16]
  rw [out_join _ (z.sp+24) 71 16]
  rw [out_join _ (z.sp+24) 70 1]
  rw [out_join _ (z.sp+24) 22 48]
  simp (disch := omega) only [Nat.add_assoc,Nat.reduceAdd,out_stable,out_store,b]
  have rem : outBytes (zero24 m z.sp) (z.sp+127) 15=leBytes 0 15 := by
    unfold zero24
    iterate 3 rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_take _ _ _ 16 (by decide),out_store]
    decide +kernel
  repeat' rw [bytes_frame g _ _ (by simp <;> omega)]
  rw [rem]
  rw [bytes_frame f _ _ (by simp <;> omega),out_join m (z.sp+46) 24 24]
  unfold zero24
  simp (disch := omega) only [out_stable,out_store,Nat.add_assoc,Nat.reduceAdd,List.append_assoc]


def zero32 (m : Memory) (sp : Nat) :=
  let m := m.writeLE (sp+127) 16 0
  let m := m.writeLE (sp+111) 16 0
  m.writeLE (sp+142) 8 0

def parent32 (m : Memory) (z : Args) (i h : Nat) :=
  let m := parentBytes (zero32 m z.sp) z i h
  let m := m.writeLE (z.sp+110) 1 128
  m.writeLE (z.sp+150) 2 0xb006

theorem construct32 (m : Memory) (z : Args) (i h : Nat) :
    MemFrame m (parent32 m z i h) [(z.sp+24,z.sp+152)] ∧
    outBytes (parent32 m z i h) (z.sp+24) 128 =
      group (parentAddress z i h) (outBytes m (z.sp+46) 32) (outBytes m (z.sp+78) 32) := by
  have f : MemFrame m (zero32 m z.sp) [(z.sp+111,z.sp+150)] := by
    unfold zero32
    iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  obtain ⟨g,b⟩ := parent_ok (zero32 m z.sp) z i h
  unfold parent32
  constructor
  · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact f.trans g (by simp;intros;omega)
  have tail : Digest.D64.trailer (128+(22+(32+32)))=
    leBytes 128 1 ++ leBytes 0 16 ++ leBytes 0 15 ++ leBytes 0 8 ++ leBytes 0xb006 2 := by decide +kernel
  simp only [group,final,List.length_append,Digest.comp_len,out_len,tail]
  rw [out_join _ (z.sp+24) 126 2]
  rw [out_join _ (z.sp+24) 118 8]
  rw [out_join _ (z.sp+24) 103 15]
  rw [out_join _ (z.sp+24) 87 16]
  rw [out_join _ (z.sp+24) 86 1]
  rw [out_join _ (z.sp+24) 22 64]
  simp (disch := omega) only [Nat.add_assoc,Nat.reduceAdd,out_stable,out_store,b]
  have rem : outBytes (zero32 m z.sp) (z.sp+127) 15=leBytes 0 15 := by
    unfold zero32
    iterate 2 rw [out_stable _ _ _ _ _ _ (by omega)]
    rw [out_take _ _ _ 16 (by decide),out_store]
    decide +kernel
  repeat' rw [bytes_frame g _ _ (by simp <;> omega)]
  rw [rem]
  rw [bytes_frame f _ _ (by simp <;> omega),out_join m (z.sp+46) 32 32]
  unfold zero32
  simp (disch := omega) only [out_stable,out_store,Nat.add_assoc,Nat.reduceAdd,List.append_assoc]

end Sha.Tree
end HarnessX86.Process
