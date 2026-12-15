import HarnessX86.IEnter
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
variable {z : Args}

theorem startup (e : Room z s.mem) (mt : t.mem=startMem s z) :
    MemFrame s.mem t.mem [(z.sp,z.sp+352)] ∧
    slots s t.mem (z.sp+304) pushes ∧ t.mem.readLE (z.sp+40) 8=z.d ∧
    (headAt t.mem z.sp).part 0 24=(adrs s.mem z.addr).compress ++ (z.left s.mem).part 0 2 ∧
    t.mem.readLE (z.sp+20) 4=revBytesNat 8 (s.mem.readLE z.addr 8)/16777216%4294967296 := by
  let m := ((spill s (z.sp+304) pushes).writeLE (z.sp+40) 8 z.d).writeLE (z.sp+38) 2 (s.mem.readLE z.l 2)
  have f0 : MemFrame (spill s (z.sp+304) pushes) m [(z.sp+38,z.sp+48)] := by
    unfold m
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have f : MemFrame s.mem m [(z.sp,z.sp+352)] :=
    (spill_frame _ _ _).trans f0 (by simp [pushes];intros;omega)
  have ne := e.na
  have hd := e.hd
  have eq : t.mem=Thash.encAddr m (z.sp+16) z.addr := by
    rw [mt]
    unfold Thash.encAddr
    simp (disch := (simp;omega)) only [f.readLE]
    rfl
  obtain ⟨g,x⟩ := Thash.encode m (z.sp+16) z.addr
  rw [← eq] at g x
  refine ⟨f.trans g (by simp;intros;omega),
    ((spill_ok _ _ _).frame f0 (by simp [pushes] <;> omega)).frame g (by simp [pushes] <;> omega),
    ?_,?_,?_⟩
  · rw [g.readLE _ _ (by simp <;> omega)]
    unfold m
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · change outBytes t.mem (z.sp+16) 24=(adrs s.mem z.addr).compress ++ outBytes s.mem z.l 2
    rw [out_join _ _ 22 2,x,adrs_frame f _ (by simp;omega),
      show z.sp+16+22=z.sp+38 by omega,bytes_frame g _ _ (by simp <;> omega)]
    unfold m
    rw [out_store,out_read]
  · rw [mt]
    unfold startMem
    simp (disch := omega) only [readLE_writeLE_disjoint]
    rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),
      show z.sp+20-(z.sp+17)=3 by omega]

theorem clear (s : State) (sp : Nat) (pc : s.rip=0x20b16b#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+128)) (hs : sp+360≤2^47)
    (hw : s.mem.accessible sp 360 true) :
    ReachesRet image 0x20b1bb s fun t =>
      t.regs=s.regs ∧ t.xmm=s.xmm ∧ MemFrame s.mem t.mem [(sp+112,sp+304)] := by
  janus64_run until [0x20b1bb]
  iterate 12 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
  exact MemFrame.refl _ _

end Sha.SmallPair
end HarnessX86.Process
