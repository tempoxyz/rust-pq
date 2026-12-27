import HarnessX86.OLoop32
import HarnessX86.OEnd
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

def pushed := [3,12,13,14,15,5]
def home (s : State) (z : Args) :=
  let m := spill s (z.sp+360) pushed
  let m := m.writeLE (z.sp+64) 8 z.a
  let m := m.writeLE (z.sp+88) 8 z.prev
  let m := m.writeLE (z.sp+96) 8 z.d
  m.writeLE (z.sp+40) 8 z.len

def book (z : Args) (m : Memory) :=
  m.readLE (z.sp+96) 8=z.d ∧ m.readLE (z.sp+88) 8=z.prev

def readAt (z : Args) (s : State) (done : Nat) (v : List Word) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs 2=BitVec.ofNat 64 z.len ∧
    s.regs 1=BitVec.ofNat 64 done ∧ fixed false s.mem z.sp z.a z.len ∧ Live s v

theorem initFacts (e : Space z 416 32 s.mem) :
    MemFrame s.mem (home s z) (z.stk 416) ∧ savedSlots z s (home s z) 360 ∧
    book z (home s z) ∧ fixed false (home s z) z.sp z.a z.len := by
  have hd := e.outHi
  have ha := e.hi
  have h := e.small
  have f := spill_frame s (z.sp+360) pushed
  have g : MemFrame (spill s (z.sp+360) pushed) (home s z) [(z.sp+40,z.sp+104)] := by
    unfold home
    iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  refine ⟨f.trans g (by simp [Args.stk,pushed];intros;omega),
    (spill_ok _ _ _).frame g (by simp []),?_⟩
  simp (disch := omega) only [book,fixed,home,Bool.false_eq_true,ite_false,readLE_writeLE_disjoint,
    readLE_writeLE_self,Nat.mod_eq_of_lt (show z.len<256^8 by omega),
    Nat.mod_eq_of_lt (show z.d<256^8 by omega),Nat.mod_eq_of_lt (show z.prev<256^8 by omega),
    Nat.mod_eq_of_lt (show z.a<256^8 by omega),true_and]

theorem enter (s : State) (z : Args) (pc : s.rip=0x20b810#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+408)) (r : z.regs s) (e : Space z 416 32 s.mem)
    (b : Bank s.mem z.p v) (hv : v.length=8) :
    ReachesRet image (BitVec.ofNat 64 (if z.len<64 then 0x20b9b4 else 0x20b890)) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 2=BitVec.ofNat 64 z.len ∧ t.regs 1=0#64 ∧
      Live t v ∧ (if z.len<64 then t.mem=home s z else
        t.regs 0=64#64 ∧ aux t v ∧ t.mem=shadow (home s z) z.sp v) := by
  obtain ⟨h7,h6,h2,h1,h8⟩ := r
  obtain ⟨a,b,c,d,e4,f,g,h⟩ := W32.bank_eight b hv
  have top := e.top
  have hi := e.ivHi
  have hr := e.iv
  have ne := e.separate
  have hs := e.small
  have hw := e.wr (a:=z.sp) (n:=408) (by omega) (by omega)
  janus64_run until [0x20b9b4,0x20b890]
  all_goals
    simp [Live,aux,setRegF,shadow,Seed.trim32]
    exact ⟨by bv_omega,rfl⟩

theorem book.pass (b : book z m) (f : MemFrame m m1 (area z.sp)) : book z m1 :=
  ⟨(f.readLE _ _ (by simp [area])).trans b.1,(f.readLE _ _ (by simp [area])).trans b.2⟩


end Sha.Stream.S32
end HarnessX86.Process
