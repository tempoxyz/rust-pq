import HarnessX86.PLoad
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

theorem splitMask (m : Memory) (a : Nat) :
    BitVec.setWidth 64 (BitVec.ofNat 32 (m.readLE a 4)) &&& 65280#64 =
      BitVec.ofNat 64 (m.readLE a 2) &&& 65280#64 ∧
    BitVec.setWidth 64 (BitVec.ofNat 8 (m.readLE a 4)) = BitVec.ofNat 64 (m.readLE a 2%256) := by
  have q : m.readLE a 4 < 2^32 := readLE_lt _ _ _
  have low := get_low_half m a
  constructor <;> apply BitVec.eq_of_toNat_eq
  · have h : (m.readLE a 4 &&& 65280)<2^16 := Nat.and_lt_two_pow _ (by decide)
    rw [Seed.cast4,BitVec.toNat_and,BitVec.toNat_and,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : m.readLE a 4<2^64),
      Nat.mod_eq_of_lt (by omega : m.readLE a 2<2^64)]
    change (m.readLE a 4 &&& 65280) = (m.readLE a 2 &&& 65280)
    rw [← Nat.mod_eq_of_lt h,Nat.and_mod_two_pow,← low]
  · simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    omega

theorem skip16 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x20a510#64) (r : picked16 z s j start stop)
    (args : args16 z s.mem) (top : z.sp+664≤2^47)
    (hw : s.mem.accessible z.sp 664 true) (_hd : z.atBlock j+64≤2^47)
    (_ne : z.sp+664≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (_hr : s.mem.accessible (z.atBlock j) 64 false) :
    ReachesRet image 0x20a522 s fun t =>
      tail16 z t j (rawBlock s.mem z j) (payload (rawBlock s.mem z j))
        (s.mem.readLE (z.atBlock j+18) 4) ∧
      stable [12,13,14,15] s t ∧ MemFrame s.mem t.mem (b16.scratch z.sp) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14⟩ := r
  obtain ⟨blocks,total,first,last⟩ := args
  janus64_run until [0x20a522]
  refine ⟨?_,by simp [stable,setRegF],?_⟩
  · unfold tail16
    rw [show s.mem.readLE (z.atBlock j+18) 4=(rawBlock s.mem z j).get 18 4 from rfl,
      front_start,rear_start _ _ (by decide)]
    simp [rawBlock,payload,Span.get,setRegF,Nat.add_assoc,p0,p1,p2,p4,p6,p7,p8,p9,p10,p14,first]
    rw [get_high s.mem (z.atBlock j+18)]
    exact splitMask s.mem (z.atBlock j+20)
  · exact MemFrame.refl _ _


theorem skip24 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x210920#64) (r : picked24 z s j start stop)
    (_args : args24 z s.mem) (top : z.sp+648≤2^47)
    (hw : s.mem.accessible z.sp 648 true) (hd : z.atBlock j+64≤2^47)
    (ne : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (hr : s.mem.accessible (z.atBlock j) 64 false) :
    ReachesRet image 0x210943 s fun t =>
      tail24 z t j (rawBlock s.mem z j) (payload (rawBlock s.mem z j))
        (s.mem.readLE (z.atBlock j+18) 4) ∧
      MemFrame s.mem t.mem (b24.scratch z.sp) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13⟩ := r
  janus64_run until [0x210943]
  refine ⟨?_,?_⟩
  · unfold tail24
    rw [show s.mem.readLE (z.atBlock j+18) 4=(rawBlock s.mem z j).get 18 4 from rfl,
      front_start,rear_start _ _ (by decide)]
    simp [rawBlock,payload,Span.get,setRegF,Nat.add_assoc,p0,p1,p2,p3,p4,p5,p7,p9,p10,p11]
    rw [get_high s.mem (z.atBlock j+18)]
    refine ⟨(splitMask s.mem _).1,(splitMask s.mem _).2,?_⟩
    simp (disch := omega) only [small4,readLE_writeLE_self,Nat.reducePow,Seed.cast4,true_and]
  · iterate 1 apply memFrame_write_in _ _ _ _ (by simp [Code.scratch,Code.low,b24] <;> intros <;> omega)
    exact MemFrame.refl _ _


theorem skip32 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x217080#64) (r : picked32 z s j start stop)
    (_args : args32 z s.mem) (top : z.sp+648≤2^47)
    (hw : s.mem.accessible z.sp 648 true) (hd : z.atBlock j+64≤2^47)
    (ne : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (hr : s.mem.accessible (z.atBlock j) 64 false) :
    ReachesRet image 0x2170ac s fun t =>
      tail32 z t j (rawBlock s.mem z j) (payload (rawBlock s.mem z j))
        (s.mem.readLE (z.atBlock j+18) 4) ∧
      MemFrame s.mem t.mem (b32.scratch z.sp) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16⟩ := r
  janus64_run until [0x2170ac]
  refine ⟨?_,?_⟩
  · unfold tail32
    rw [show s.mem.readLE (z.atBlock j+18) 4=(rawBlock s.mem z j).get 18 4 from rfl,
      front_start,rear_start _ _ (by decide)]
    simp [rawBlock,payload,Span.get,setRegF,Nat.add_assoc,p0,p1,p3,p4,p7,p9,p10,p11,p12,p13]
    rw [get_high s.mem (z.atBlock j+18)]
    refine ⟨(splitMask s.mem _).1,(splitMask s.mem _).2,?_⟩
    simp (disch := omega) only [small4,readLE_writeLE_self,readLE_writeLE_disjoint,p16,Nat.reducePow,Seed.cast4,true_and]
  · iterate 2 apply memFrame_write_in _ _ _ _ (by simp [Code.scratch,Code.low,b32] <;> intros <;> omega)
    exact MemFrame.refl _ _

end Sha.Portable
end HarnessX86.Process
