import HarnessX86.PMark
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

theorem front_reg (b : Span) (tag : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 tag <<< 16 + BitVec.ofNat 32 (b.get 16 2)) =
      BitVec.ofNat 64 (front b tag) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_ofNat,BitVec.toNat_ofNat,front_raw,BitVec.toNat_ofNat]

theorem set16 (s : State) (sp i z : Nat) (b x : Span) (stop : Nat) (pc : s.rip=0x20a640#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (ci : s.regs 8=BitVec.ofNat 64 i)
    (h0 : s.regs 0=BitVec.ofNat 64 z) (hz : z<2^32) (z0 : z%65536=x.get 0 2)
    (hi : i<2^32) (al : sp%16=0) (hs : sp+664≤2^47)
    (hw : s.mem.accessible sp 664 true) (g : fixed16 s.mem sp b stop)
    (v : carried16 s b x) :
    ReachesRet image 0x20a750 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧
      stable [12,13,14,15] s t ∧
      t.regs 5=s.regs 5 ∧ t.mem=swapped16 (mark b16 s.mem sp b i) (sp+144) b x (revBytesNat 4 i) := by
  obtain ⟨k0,k1,k2,k3,k4,k5⟩ := g
  obtain ⟨v0,v1,v2,v3⟩ := v
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x20a750]
  refine ⟨by simp [stable,setRegF],?_⟩
  have ht : revBytesNat 4 i<2^32 := rev_bound _ _
  have md : middle x (revBytesNat 4 i)<4294967296 := middle_lt _ ht
  have tv := upper (revBytesNat 4 i) ht
  have tn := upper_nat (revBytesNat 4 i) ht
  simp only [Nat.mod_eq_of_lt hi,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq,tv,tn,front_raw,shld_middle x z _ z0 ht,Nat.mod_eq_of_lt md,
    masked _ ht,tiny,trimGet,trimRear]
  simp only [reverse4]
  rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp) (b:=sp+144) _ _ _ (by omega)]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+48) _ _ _ (by omega)]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+52) _ _ _ (by omega)]
  rfl


theorem set24 (s : State) (sp i z : Nat) (b x : Span) (stop : Nat) (pc : s.rip=0x210a30#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (ci : s.regs 13=BitVec.ofNat 64 i)
    (h0 : s.regs 0=BitVec.ofNat 64 z) (hz : z<2^32) (z0 : z%65536=x.get 0 2)
    (hi : i<2^32) (al : sp%16=0) (hs : sp+648≤2^47)
    (hw : s.mem.accessible sp 648 true) (g : fixed24 s.mem sp b stop)
    (v : carried24 s b x) :
    ReachesRet image 0x210b30 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧
      t.regs 13=s.regs 13 ∧ t.regs 12=BitVec.ofNat 64 (front b (revBytesNat 4 i)) ∧
      t.regs 15=s.regs 15 ∧ t.mem=swapped24 (mark b24 s.mem sp b i) (sp+128) b x (revBytesNat 4 i) := by
  obtain ⟨k0,k1,k2,k3⟩ := g
  obtain ⟨v0,v1,v2⟩ := v
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x210b30]
  have ht : revBytesNat 4 i<2^32 := rev_bound _ _
  have md : middle x (revBytesNat 4 i)<4294967296 := middle_lt _ ht
  have tv := upper (revBytesNat 4 i) ht
  have tn := upper_nat (revBytesNat 4 i) ht
  simp only [Nat.mod_eq_of_lt hi,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq,tv,tn,front_raw,shld_middle x z _ z0 ht,Nat.mod_eq_of_lt md,
    masked _ ht,tiny,trimGet,trimRear,Nat.mod_eq_of_lt (x.bound16 2),front_reg,true_and]
  simp only [reverse4]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+36) _ _ _ (by omega)]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+40) _ _ _ (by omega)]
  rfl


theorem set32 (s : State) (sp i z : Nat) (b x : Span) (stop : Nat) (pc : s.rip=0x2171a0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (ci : s.regs 14=BitVec.ofNat 64 i)
    (h0 : s.regs 0=BitVec.ofNat 64 z) (hz : z<2^32) (z0 : z%65536=x.get 0 2)
    (hi : i<2^32) (al : sp%16=0) (hs : sp+648≤2^47)
    (hw : s.mem.accessible sp 648 true) (g : fixed32 s.mem sp b stop)
    (v : carried32 s b x) :
    ReachesRet image 0x2172c0 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 0=16#64 ∧
      t.regs 14=s.regs 14 ∧ t.regs 5=BitVec.ofNat 64 (front b (revBytesNat 4 i)) ∧
      t.regs 13=s.regs 13 ∧ t.mem=swapped32 (mark b32 s.mem sp b i) (sp+128) b x (revBytesNat 4 i) := by
  obtain ⟨k0,k1,k2,k3,k4⟩ := g
  obtain ⟨v0,v1,v2,v3,v4⟩ := v
  have align : ∀ k : Nat, (sp+k) % 16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x2172c0]
  have ht : revBytesNat 4 i<2^32 := rev_bound _ _
  have md : middle x (revBytesNat 4 i)<4294967296 := middle_lt _ ht
  have tv := upper (revBytesNat 4 i) ht
  have tn := upper_nat (revBytesNat 4 i) ht
  simp only [Nat.mod_eq_of_lt hi,BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
    BitVec.setWidth_eq,tv,tn,front_raw,shld_middle x z _ z0 ht,Nat.mod_eq_of_lt md,
    masked _ ht,tiny,trimGet,trimRear,Nat.mod_eq_of_lt (x.bound16 2),front_reg,true_and]
  simp only [reverse4]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+52) _ _ _ (by omega)]
  iterate 2 rw [← Janus.Arm64.Memory.writeLE_comm (a:=sp+56) _ _ _ (by omega)]
  rfl

end Sha.Portable
end HarnessX86.Process
