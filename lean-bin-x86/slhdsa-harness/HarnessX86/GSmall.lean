import HarnessX86.GInline
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

theorem start16 : Start g16 := by
  intro s sp p pk e pc r dl dh hh eq
  have lo := e.min
  unfold src at lo
  have hi : sp+688≤2^47 := e.hi
  have gap : g16.gap=496 := rfl
  refine chain (first16 s sp p.d p.hp pc r hh e.al hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t1,t14,zero,mt⟩
  obtain ⟨clear,a,c⟩ := clear16_ok s sp p.hp hh hi
  rw [← mt] at clear a c
  have spill : MemFrame s.mem (savedMem g16 s sp) [(sp+408,sp+456)] := by
    have g := savedFrame g16 s sp
    simpa [Nat.add_assoc] using g
  have ft : MemFrame s.mem t.mem [(sp+20,sp+456)] := spill.trans clear (by simp;intros;omega)
  have et := e.pass ft (by simp;omega)
  have seed : outBytes t.mem 0x1228dda 16=pk := (bytes_frame ft _ _ (by simp;omega)).trans eq
  refine chain (Seed.inline218c20 t sp tp t4 e.al (by omega) (by omega)
    (et.wr (by omega) (by omega)) et.const.rom zero
    (accessible_mono _ et.input (by decide) (by decide))) ?_
  rintro u up ⟨u4,u1,u14,u7,fu,b⟩
  rw [seed] at b
  have eu := et.pass fu (by simp;omega)
  have r7 : u.regs 7=BitVec.ofNat 64 (p.d-1) := by rw [u7,t7];bv_omega
  refine (next16 u sp p up u4 (u1.trans t1) r7 (u14.trans t14)
    ((fu.readLE _ _ (by simp)).trans a) dh hh (by omega) hi (eu.wr (by omega) (by omega))).mono ?_
  rintro y ⟨y4,yr,save,my⟩
  have f := memFrame_writeLE' u.mem sp 4 (p.d-1)
  have j : MemFrame (savedMem g16 s sp) u.mem [(sp+20,sp+400)] :=
    clear.trans fu (by simp;intros;omega)
  refine ⟨y4,yr,save,_,my,j.trans f ?_,?_,b.pass f (by simp),?_⟩
  · simp;intros;omega
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · intro _
    rw [f.readLE _ _ (by simp),fu.readLE _ _ (by simp),c]

end Sha.Gen
end HarnessX86.Process
