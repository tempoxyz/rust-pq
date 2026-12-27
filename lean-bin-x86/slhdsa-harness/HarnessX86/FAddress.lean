import HarnessX86.FScope
import HarnessX86.RCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def words (m : Memory) (b : Nat) (z : Args) (i j : Nat) :=
  let m := m.writeLE b 4 (revBytesNat 4 z.layer)
  let m := m.writeLE (b+4) 4 0
  let m := m.writeLE (b+8) 8 (revBytesNat 8 z.tree)
  let m := m.writeLE (b+16) 4 (revBytesNat 4 Spec.FORS_TREE)
  let m := m.writeLE (b+20) 4 (revBytesNat 4 z.kp)
  let m := m.writeLE (b+24) 4 (revBytesNat 4 i)
  m.writeLE (b+28) 4 (revBytesNat 4 j)

theorem words_ok (m : Memory) (b : Nat) (z : Args) (i j : Nat) (ht : z.tree < 2^64) :
    MemFrame m (words m b z i j) [(b,b+32)] ∧
    outBytes (words m b z i j) b 32 = ({z.address with word2:=i,word3:=j} : Spec.Adrs).bytes := by
  unfold words Args.address Spec.Adrs.bytes
  constructor
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  simp only
  rw [toByte64 z.tree ht]
  rw [out_join _ b 28 4,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [out_join _ b 24 4,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [out_join _ b 20 4,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [out_join _ b 16 4,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [out_join _ b 8 8,out_stable _ _ _ _ _ _ (by omega),out_store]
  rw [out_join _ b 4 4,out_stable _ _ _ _ _ _ (by omega),out_store,out_store]
  simp only [leBytes_rev,List.append_assoc]

structure Fields (f : F) (z : Args) (m : Memory) (h : Nat) : Prop where
  layer : m.readLE (z.sp+36) 4 = revBytesNat 4 z.layer
  tree : m.readLE (z.sp+f.be) 8 = revBytesNat 8 z.tree
  typ : m.readLE (z.sp+32) 4 = revBytesNat 4 Spec.FORS_TREE
  kp : m.readLE (z.sp+28) 4 = revBytesNat 4 z.kp
  height : m.readLE (z.sp+8) 8 = h

def Serialize (f : F) (l : Lane) : Prop :=
  ∀ (s : State) (z : Args) (h j : Nat),
    s.rip = BitVec.ofNat 64 l.one.done → s.regs 4 = BitVec.ofNat 64 z.sp →
    s.regs 14 = BitVec.ofNat 64 j → h < 2^32 → j < 2^32 →
    z.sp+f.bb+32 ≤ 2^47 → s.mem.accessible z.sp (f.bb+32) true → Fields f z s.mem h →
    ReachesRet image (BitVec.ofNat 64 l.two.head) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 0 = s.regs 0 ∧ t.regs 15 = 0 ∧
      t.mem = words s.mem (z.sp+f.bb) z h j

macro "f_ser " hd:num : tactic => `(tactic| (
  rintro s z h j pc h4 h14 hh hj up hw ⟨hl,ht,hy,hk,hi⟩
  simp only [Nat.add_assoc,Nat.reduceAdd] at up hw
  have ly : revBytesNat 4 z.layer < 4294967296 := rev_bound _ _
  have kp : revBytesNat 4 z.kp < 4294967296 := rev_bound _ _
  have hb : revBytesNat 4 h < 4294967296 := rev_bound _ _
  have jb : revBytesNat 4 j < 4294967296 := rev_bound _ _
  janus64_run until [$hd]
  refine ⟨?_,?_⟩
  · intro w hw w15
    simp [Stream.live] at hw
    simp [setRegF,w15,show w ≠ 1 by omega,show w ≠ 2 by omega,show w ≠ 6 by omega]
  · simp only [Nat.mod_eq_of_lt ly,Nat.mod_eq_of_lt kp,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt jb,
      Nat.mod_eq_of_lt (show j < 4294967296 from hj),Nat.mod_eq_of_lt (show h < 4294967296 from hh)]
    all_goals rfl))

theorem serf16L : Serialize f16 f16L := by f_ser 0x21b4cd
theorem serf16R : Serialize f16 f16R := by f_ser 0x21b59d
theorem serf24L : Serialize f24 f24L := by f_ser 0x21eaed
theorem serf24R : Serialize f24 f24R := by f_ser 0x21ebbd
theorem serf32L : Serialize f32 f32L := by f_ser 0x2223cd
theorem serf32R : Serialize f32 f32R := by f_ser 0x22249d

end Forest
end HarnessX86.Process
