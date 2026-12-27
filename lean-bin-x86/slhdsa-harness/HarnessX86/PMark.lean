import HarnessX86.PGear
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}

def mark (c : Code) (m : Memory) (sp : Nat) (b : Span) (i : Nat) :=
  let tag := revBytesNat 4 i
  let m := if c.n=16 then m.writeLE (sp+4) 4 i else m
  let m := zeroBlocks m (sp+c.o+64) 12
  let m := if c.n=16 then m.writeLE sp 4 (front b tag) else m
  let m := m.writeLE (sp+c.metaAt) 4 ((tag/65536) &&& 65280)
  m.writeLE (sp+c.metaAt+4) 4 (tag/65536%256)

theorem mark_ok (c : Code) (m : Memory) (sp : Nat) (b : Span) (hi : i<2^32)
    (l : c.Layout) :
    MemFrame m (mark c m sp b i) (c.hot sp) ∧
    c.sites sp b (revBytesNat 4 i) (mark c m sp b i) ∧
    (c.n=16 → (mark c m sp b i).readLE (sp+4) 4=i) := by
  have off := l.offset
  have r := l.place.1
  have acc : c.acc=c.target+256 := rfl
  have low : 36≤c.metaAt ∧ c.metaAt≤52 := by rcases l.sizes with h|h|h <;> simp [Code.metaAt,h]
  have e : ((revBytesNat 4 i/65536) &&& 65280)<4294967296 :=
    Nat.and_lt_two_pow _ (by decide : 65280<2^32)
  have hd := front_lt b (revBytesNat 4 i)
  unfold mark Code.sites
  simp only [zeroBlocks_ok]
  by_cases hn : c.n=16
  · simp only [hn,ite_true]
    refine ⟨?_,⟨?_,?_,fun _ => ?_⟩,fun _ => ?_⟩
    · iterate 5 apply memFrame_write_in _ _ _ _ (by simp [Code.hot,hn];intros;omega)
      exact MemFrame.refl _ _
    all_goals
      repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
      rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · simp only [hn,ite_false]
    refine ⟨?_,⟨?_,?_,fun h => False.elim h⟩,fun h => False.elim h⟩
    · iterate 3 apply memFrame_write_in _ _ _ _ (by simp [Code.hot,hn];intros;omega)
      exact MemFrame.refl _ _
    all_goals
      repeat rw [readLE_writeLE_disjoint _ _ (by omega)]
      rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem upper (tag : Nat) (ht : tag<2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 tag >>> 16) = BitVec.ofNat 64 (tag/65536) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt ht]

theorem upper_nat (tag : Nat) (ht : tag<2^32) :
    (BitVec.ofNat 32 tag >>> 16).toNat=tag/65536 := by
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ht,Nat.shiftRight_eq_div_pow]

theorem masked (tag : Nat) (ht : tag<2^32) :
    (tag/65536%4294967296 &&& 65280)%4294967296=tag/65536 &&& 65280 := by
  rw [Nat.mod_eq_of_lt (by omega : tag/65536<4294967296),
    Nat.mod_eq_of_lt (Nat.and_lt_two_pow _ (by decide : 65280<2^32))]

theorem tiny (tag : Nat) : tag/65536%256%4294967296=tag/65536%256 := by omega

theorem trimGet (x : Span) (j : Nat) : x.get j 4%4294967296=x.get j 4 :=
  Nat.mod_eq_of_lt (x.bound4 j)

theorem trimRear (b x : Span) (n : Nat) : rear b x n%4294967296=rear b x n :=
  Nat.mod_eq_of_lt (rear_lt _ _ _)

end Sha.Portable
end HarnessX86.Process
