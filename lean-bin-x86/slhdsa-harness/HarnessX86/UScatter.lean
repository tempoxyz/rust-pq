import HarnessX86.UConfig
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

def scatter (m : Memory) (sp a first : Nat) : Nat → Memory
  | 0 => m
  | k+1 => (scatter m sp a first k).writeLE (sp+(78+16*(first+k))) 16
      (m.readLE (a+(64*(first+k)+22)) 16)

theorem scatter_ok (m : Memory) (sp a i k : Nat) :
    MemFrame m (scatter m sp a i k) [(sp+78+16*i,sp+78+16*(i+k))] ∧
    outBytes (scatter m sp a i k) (sp+78+16*i) (16*k)=values m a 16 i k := by
  induction k with
  | zero => exact ⟨MemFrame.refl _ _,rfl⟩
  | succ k ih =>
    rw [scatter]
    constructor
    · exact memFrame_write_in (ih.1.mono (by simp;intros;omega)) _ _ _ (by simp;intros;omega)
    rw [Nat.mul_succ,out_join,show sp+(78+16*(i+k))=sp+78+16*i+16*k by omega,
      out_store,out_stable _ _ _ _ _ _ (by omega),out_read,ih.2,vals_add]
    simp [values,List.range_succ,Nat.add_assoc]

def Portion (pc rev i k : Nat) :=
  ∀ (s : State) (sp a : Nat), s.rip=BitVec.ofNat 64 pc → s.regs 4=BitVec.ofNat 64 sp →
    s.regs 12=BitVec.ofNat 64 a → sp+952≤2^47 → a+4288≤2^47 →
    (sp+952≤a ∨ a+4288≤sp) → s.mem.accessible sp 952 true → s.mem.accessible a 4288 false →
    ReachesRet image (BitVec.ofNat 64 rev) s fun t =>
      t.regs=s.regs ∧ MemFrame s.mem t.mem [(sp+78+16*i,sp+78+16*(i+k))] ∧
      outBytes t.mem (sp+78+16*i) (16*k)=values s.mem a 16 i k

macro "take_seven " dst:term " fromIndex " i:term : tactic => `(tactic| (
  intro s sp a pc h4 h12 hs ha ne hw hr
  have run : ReachesRet image (BitVec.ofNat 64 $dst:term) s fun t =>
      t.regs=s.regs ∧ t.mem=scatter s.mem sp a $i:term 7 := by
    janus64_run until [$dst:term]
    all_goals rfl
  refine run.mono ?_
  rintro t ⟨g,m⟩
  refine ⟨g,?_⟩
  rw [m]
  exact scatter_ok _ _ _ _ _))

theorem Portion.append {p q r i k n : Nat} (f : Portion p q i k) (u : Portion q r (i+k) n)
    (b : i+k+n≤35) : Portion p r i (k+n) := by
  intro s sp a pc h4 h12 hs ha ne hw hr
  refine chain (f s sp a pc h4 h12 hs ha ne hw hr) ?_
  rintro t tp ⟨g,ft,bs⟩
  refine (u t sp a tp (by rw [g,h4]) (by rw [g,h12]) hs ha ne
    ((ft.accessible _ _ _).trans hw) ((ft.accessible _ _ _).trans hr)).mono ?_
  rintro y ⟨g',fy,ys⟩
  refine ⟨g'.trans g,ft.trans fy (by simp;intros;omega),?_⟩
  rw [Nat.mul_add,out_join,bytes_frame fy _ _ (by simp;omega),bs,
    show sp+78+16*i+16*k=sp+78+16*(i+k) by omega,ys,
    vals_pass ft (by simp;omega) (by decide) (by omega),vals_add]

end Sha.Thash
end HarnessX86.Process
