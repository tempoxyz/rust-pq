import HarnessX86.UFeed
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
open Spec.SHA256 (Word schedule compress blockAt)
open Digest.D32 (run)
variable {v : List Word} {o target : Nat}

def narrow (sp : Nat) := [(sp-280,sp+40),(sp+48,sp+56),(sp+696,sp+952)]

theorem round16 (s : State) (sp i : Nat) (v : List Word) (hi : i<10)
    (pc : s.rip=0x20af60#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h1 : s.regs 1=BitVec.ofNat 64 (64*i)) (r : Live s v)
    (lo : 0x227db0≤sp-280) (hs : sp+952≤2^47)
    (hw : s.mem.accessible (sp-280) 1232 true) (rom : Constants s.mem)
    (data : outBytes s.mem (sp+56) 640=msg) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=10 then 0x20b0a3 else 0x20af60)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 1=BitVec.ofNat 64 (64*(i+1)) ∧
      Live t (compress v (blockAt msg i)) ∧ MemFrame s.mem t.mem (narrow sp) := by
  refine chain (forward16 s sp i pc h4 h1 (by omega) hs (accessible_mono _ hw (by omega) (by omega)) r hi) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,tv,mt⟩
  let src := {s with mem:=scratch1 s.mem sp i v}
  obtain ⟨f,w⟩ := scratch1_ok s.mem sp i v hi
  have fm : MemFrame s.mem src.mem [(sp+8,sp+16),(sp+48,sp+56)] := f
  have wx := (fm.accessible _ _ _).trans hw
  refine chain (call32 src t sp (sp+696) (sp+56) (64*i) 640 0x20af84 tp t4 t7 t6 t2 t1 mt
    lo (by omega) (by decide) hs (by omega) (by omega) (by omega) (by omega)
    (accessible_mono _ wx (by omega) (by omega)) (accessible_mono _ wx (by omega) (by omega))
    (accessible_read_of_write _ (accessible_mono _ wx (by omega) (by omega)))
    (rom.pass f (by simp <;> omega))) ?_
  rintro u up ⟨u4,_,g,fu,bank⟩
  have wu : Waiting u.mem sp i v := by
    unfold Waiting
    rw [fu.readLE _ _ (by simp <;> omega),fu.readLE _ _ (by simp <;> omega),fu.readLE _ _ (by simp <;> omega)]
    exact w
  have link : MemFrame s.mem u.mem (narrow sp) := fm.trans fu (by simp [narrow];intros;omega)
  have wu0 := (link.accessible _ _ _).trans hw
  refine chain (open16 u sp i up u4 hs (accessible_mono _ wu0 (by omega) (by omega)) (tv.next g) wu) ?_
  rintro a ap ⟨a4,a8,ar,ma⟩
  obtain ⟨fa,st⟩ := scratch2_ok wu
  rw [← ma] at fa st
  have joined : MemFrame s.mem a.mem (narrow sp) :=
    link.trans fa (by simp [narrow];intros;omega)
  have wa := (joined.accessible _ _ _).trans hw
  have ba : Bank a.mem (sp+696) (schedule (blockAt msg i)) := by
    rw [bytes_frame fm _ _ (by simp <;> omega),out_take _ _ _ (640-64*i) (by omega),
      out_drop _ _ _ _ (by omega),data] at bank
    exact bank.pass fa (by simp)
  refine chain (round20afc0.correct (p:=sp+696) rfl hs ap a4 a8 ar
    (accessible_read_of_write _ (accessible_mono _ wa (by omega) (by omega)))
    (rom.rom.frame joined (by simp [narrow] <;> omega)) ba) ?_
  rintro b bp ⟨b4,_,_,mb,mir,bv⟩
  have wb := (by rw [mb];exact accessible_mono _ wa (by omega) (by omega) : b.mem.accessible sp 952 true)
  refine (add16 b sp i v _ bp b4 hs wb bv mir (by rw [mb];exact st) hi).mono ?_
  rintro t ⟨r4,r1,r',m⟩
  rw [W32.feed_spec,m,mb]
  exact ⟨r4,r1,r',joined⟩

theorem runSmall (k : Nat) (hk : 0<k) (l : i+k=10)
    (pc : s.rip=0x20af60#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h1 : s.regs 1=BitVec.ofNat 64 (64*i)) (r : Live s (run v msg i))
    (lo : 0x227db0≤sp-280) (hs : sp+952≤2^47)
    (hw : s.mem.accessible (sp-280) 1232 true) (rom : Constants s.mem)
    (data : outBytes s.mem (sp+56) 640=msg) :
    ReachesRet image 0x20b0a3 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ Live t (run v msg 10) ∧ MemFrame s.mem t.mem (narrow sp) := by
  induction k generalizing i s with
  | zero => omega
  | succ k ih =>
    refine chain (round16 s sp i _ (by omega) pc h4 h1 r lo hs hw rom data) ?_
    rintro t tp ⟨t4,t1,rt,f⟩
    rw [← Digest.D32.succ] at rt
    by_cases eq : i+1=10
    · rw [ite_eq_left eq] at tp
      rw [eq] at rt
      exact ReachesRet.done tp ⟨t4,rt,f⟩
    · rw [ite_eq_right eq] at tp
      refine (ih (by omega) (i:=i+1) (by omega) tp t4 t1 rt ((f.accessible _ _ _).trans hw)
        (rom.pass f (by simp [narrow] <;> omega))
        ((bytes_frame f _ _ (by simp [narrow] <;> omega)).trans data)).mono ?_
      rintro u ⟨u4,ru,g⟩
      exact ⟨u4,ru,f.trans g (fun _ _ o => ⟨o,o⟩)⟩

end Sha.Thash
end HarnessX86.Process
