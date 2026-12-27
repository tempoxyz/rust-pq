import HarnessX86.OLoop64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

def pushed := [3,12,13,14,15,5]
def home (s : State) (z : Args) :=
  let m := spill s (z.sp+152) pushed
  (m.writeLE (z.sp+144) 8 z.prev).writeLE (z.sp+136) 8 z.d
def initial (s : State) (z : Args) := swapBank (home s z) s.mem z.sp z.p

def book (z : Args) (m : Memory) :=
  m.readLE (z.sp+136) 8=z.d ∧ m.readLE (z.sp+144) 8=z.prev

def readAt (z : Args) (s : State) (done : Nat) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs 14=BitVec.ofNat 64 z.len ∧
    s.regs 3=BitVec.ofNat 64 done ∧ s.regs 13=BitVec.ofNat 64 z.a

theorem initFacts (e : Space z 208 64 s.mem) (b : Bank s.mem z.p v) (hv : v.length=8) :
    let t := initial s z
    MemFrame s.mem t (z.stk 208) ∧ savedSlots z s t 152 ∧ book z t ∧ Bank t (z.sp+64) v := by
  intro t
  have hd := e.outHi
  have h := e.small
  have f := spill_frame s (z.sp+152) pushed
  have g : MemFrame (spill s (z.sp+152) pushed) (home s z) [(z.sp+136,z.sp+152)] := by
    unfold home
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have bm : book z (home s z) := by
    unfold book home
    rw [readLE_writeLE_self,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self]
    exact ⟨Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨w,bv⟩ := swap s.mem (home s z) z.sp z.p b hv
  have k := g.trans w (rs'':=[(z.sp+64,z.sp+152)]) (by simp;intros;omega)
  exact ⟨f.trans k (by simp [Args.stk,pushed];intros;omega),
    (spill_ok _ _ _).frame k (by simp []),⟨(w.readLE _ _ (by simp)).trans bm.1,
      (w.readLE _ _ (by simp)).trans bm.2⟩,bv⟩

theorem enter (s : State) (z : Args) (pc : s.rip=0x211be0#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+200)) (r : z.regs s) (e : Space z 208 64 s.mem) :
    ReachesRet image (BitVec.ofNat 64 (if z.len<128 then 0x211ca1 else 0x211c50)) s fun t =>
      (if z.len<128 then readAt z t 0 else regs false t z.sp z.a z.len 0) ∧ t.mem=initial s z := by
  obtain ⟨h7,h6,h2,h1,h8⟩ := r
  have al := e.align
  have top := e.top
  have hd := e.outHi
  have hi := e.ivHi
  have hr := e.iv
  have ne := e.separate
  have hs := e.small
  have hw := e.wr (a:=z.sp) (n:=200) (by omega) (by omega)
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [al,align] until [0x211ca1,0x211c50]
  all_goals
    refine ⟨?_,?_⟩
    · simp [regs,readAt,setRegF] <;> bv_omega
    · rfl

theorem book.pass (b : book z m) (f : MemFrame m m1 (area z.sp)) : book z m1 :=
  ⟨(f.readLE _ _ (by simp [area])).trans b.1,(f.readLE _ _ (by simp [area])).trans b.2⟩

end Sha.Stream.S64
end HarnessX86.Process
