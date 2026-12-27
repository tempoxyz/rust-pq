import HarnessX86.PBatch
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
variable {z : Batch}

theorem midPacked (x : Span) (tag : Nat) (ht : tag<2^32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 (x.get 0 2)) <<< 16))
         ||| BitVec.setWidth 32 (BitVec.ofNat 64 (tag/65536 &&& 65280))))
       ||| BitVec.setWidth 32 (BitVec.ofNat 64 (tag/65536%256))).toNat % 4294967296 = middle x tag := by
  have h := x.bound2 0
  have k : tag/65536<65536 := by omega
  have hh : (tag/65536 &&& 65280)<65536 := Nat.and_lt_two_pow _ (by decide : 65280<2^16)
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32≤64),BitVec.setWidth_eq,
    BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,
    Nat.shiftLeft_eq,Nat.reducePow]
  rw [Nat.mod_eq_of_lt (by omega : x.get 0 2<18446744073709551616)]
  rw [show (tag/65536 &&& 65280)%18446744073709551616%4294967296=tag/65536 &&& 65280 by omega,
    show tag/65536%256%18446744073709551616%4294967296=tag/65536%256 by omega,
    Nat.or_assoc,highLow _ k,join16 _ _ k]
  unfold middle;omega

theorem put16 (s : State) (z : Batch) (j : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (pc : s.rip=0x20a522#64) (r : tail16 z s j b x tag)
    (top : z.sp+664≤2^47) (hw : s.mem.accessible z.sp 664 true)
    (hd : z.atBlock j+64≤2^47) (nd : z.sp+664≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (wd : s.mem.accessible (z.atBlock j) 64 true) (hj : j<z.total) (h : z.total≤128) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.total then 0x20a90b else 0x20a556)) s fun t =>
      Outer b16 z t (j+1) ∧ stable [12,13,14,15] s t ∧
      t.mem=store16 s.mem (z.atBlock j) b x tag := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13⟩ := r
  janus64_run until [0x20a90b,0x20a556]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,by simp [stable,setRegF],?_⟩
    · simp [Outer,b16,setRegF]
      all_goals first | assumption | bv_omega
    · dsimp only
      simp only [trimGet,trimRear]
      rw [Nat.mod_eq_of_lt (front_lt b tag),midPacked x tag ht]
      rfl


theorem put24 (s : State) (z : Batch) (j : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (pc : s.rip=0x210943#64) (r : tail24 z s j b x tag)
    (top : z.sp+648≤2^47) (hw : s.mem.accessible z.sp 648 true)
    (hd : z.atBlock j+64≤2^47) (nd : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (wd : s.mem.accessible (z.atBlock j) 64 true) (hj : j<z.total) (h : z.total≤128) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.total then 0x210d1c else 0x21097a)) s fun t =>
      Outer b24 z t (j+1) ∧
      t.mem=store24 s.mem (z.atBlock j) b x tag := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16⟩ := r
  janus64_run until [0x210d1c,0x21097a]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_⟩
    · simp [Outer,b24,setRegF]
      all_goals first | assumption | bv_omega
    · dsimp only
      simp only [trimGet,trimRear]
      rw [Nat.mod_eq_of_lt (front_lt b tag),midPacked x tag ht]
      rfl


theorem put32 (s : State) (z : Batch) (j : Nat) (b x : Span) (tag : Nat) (ht : tag<2^32)
    (pc : s.rip=0x2170ac#64) (r : tail32 z s j b x tag)
    (top : z.sp+648≤2^47) (hw : s.mem.accessible z.sp 648 true)
    (hd : z.atBlock j+64≤2^47) (nd : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (wd : s.mem.accessible (z.atBlock j) 64 true) (hj : j<z.total) (h : z.total≤128) :
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.total then 0x2174de else 0x2170f4)) s fun t =>
      Outer b32 z t (j+1) ∧
      t.mem=store32 s.mem (z.atBlock j) b x tag := by
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,g12,g13,g14,g15,g16,g17,g18⟩ := r
  janus64_run until [0x2174de,0x2170f4]
  all_goals
    split <;> first | (apply ReachesRet.done rfl) | bv_omega
    refine ⟨?_,?_⟩
    · simp [Outer,b32,setRegF]
      all_goals first | assumption | bv_omega
    · dsimp only
      simp only [trimGet,trimRear]
      rw [Nat.mod_eq_of_lt (front_lt b tag),midPacked x tag ht]
      rfl

end Sha.Portable
end HarnessX86.Process
