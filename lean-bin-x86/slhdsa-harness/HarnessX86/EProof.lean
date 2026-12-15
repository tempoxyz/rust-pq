import HarnessX86.EStore
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Seed
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open W32 (swaps swaps_zero swaps_join swap_four swap_one)
variable {p b : Nat} {pk : Bytes}

def Exit (atPc : Nat) :=
  ∀ (s t : State) (sp ret : Nat), t.rip=BitVec.ofNat 64 atPc →
    t.regs 4=BitVec.ofNat 64 sp → sp+544≤2^47 → ret<2^47 →
    t.mem.accessible (sp+488) 56 true → slots s t.mem (sp+488) pushes →
    t.mem.readLE (sp+536) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+544) ∧ saved s u ∧ u.mem=t.mem

macro "seed_exit" : tactic => `(tactic| (
  intro s t sp ret pc h4 hs hr hw h ra
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc] at g3 g12 g13 g14 g15 g5
  janus64_run
  all_goals simp [saved,setRegF] <;> bv_omega))

theorem ret24 : Exit 0x20e962 := by seed_exit
theorem ret32 : Exit 0x215007 := by seed_exit

def Store (n final done : Nat) :=
  ∀ (s : State) (sp d a : Nat) (v : List Spec.SHA256.Word),
    s.rip=BitVec.ofNat 64 final → s.regs 4=BitVec.ofNat 64 sp →
    s.mem.readLE (sp+16) 8=a → s.mem.readLE (sp+24) 8=d →
    sp%16=0 → sp+96≤2^47 → a+n≤2^47 → d+(96+n)≤2^47 →
    (sp+96≤d ∨ d+(96+n)≤sp) → (a+n≤d ∨ d+(96+n)≤a) →
    s.mem.accessible sp 96 false → s.mem.accessible a n false →
    s.mem.accessible d (96+n) true → topReady s sp v →
    ReachesRet image (BitVec.ofNat 64 done) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=publish s.mem sp d a n v

def Prepare (n entry final : Nat) :=
  ∀ (s : State) (sp d a : Nat), s.rip=BitVec.ofNat 64 entry →
    s.regs 4=BitVec.ofNat 64 (sp+536) → s.regs 7=BitVec.ofNat 64 d → s.regs 6=BitVec.ofNat 64 a →
    sp%16=0 → sp+536≤2^47 → d<2^47 → s.mem.accessible (sp-1400) 1936 true → a+n≤2^47 →
    (sp+536≤a ∨ a+n≤sp-1400) → s.mem.accessible a n false →
    0x227db0≤sp-1400 → Constants s.mem →
    ReachesRet image (BitVec.ofNat 64 final) s fun t => Ready s t sp a d n

def Correct (n entry : Nat) :=
  ∀ (s : State) (sp d a ret : Nat), s.rip=BitVec.ofNat 64 entry →
    s.regs 4=BitVec.ofNat 64 (sp+536) → s.regs 7=BitVec.ofNat 64 d → s.regs 6=BitVec.ofNat 64 a →
    sp%16=0 → 0x227db0≤sp-1400 → sp+544≤2^47 → d+96+n≤2^47 → a+n≤2^47 →
    (sp+544≤a ∨ a+n≤sp-1400) → (sp+544≤d ∨ d+96+n≤sp-1400) → (a+n≤d ∨ d+96+n≤a) →
    s.mem.accessible (sp-1400) 1944 true → s.mem.accessible d (96+n) true →
    s.mem.accessible a n false → Constants s.mem → ret<2^47 → s.mem.readLE (sp+536) 8=ret →
    ReachesRet image (BitVec.ofNat 64 ret) s fun u =>
      u.regs 4=BitVec.ofNat 64 (sp+544) ∧ saved s u ∧
      MemFrame s.mem u.mem [(sp-1400,sp+536),(d,d+96+n)] ∧
      Cached u.mem d n (outBytes s.mem a n)

theorem correct {entry final done : Nat} (sz : n=24 ∨ n=32)
    (pre : Prepare n entry final) (pub : Store n final done) (leave : Exit done) :
    Correct n entry := by
  intro s sp d a ret pc h4 h7 h6 al lo hi hd ha na nd ne hw wd hr c retHi ra
  refine chain (pre s sp d a pc h4 h7 h6 al (by omega) (by omega)
    (accessible_mono _ hw (by omega) (by omega)) ha (by omega) hr lo c) ?_
  intro t tp h
  have f := h.frame
  refine chain (pub t sp d a _ tp h.r4 h.src h.dest al (by omega) ha (by omega) (by omega) (by omega)
    ((f.accessible _ _ _).trans (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega))))
    ((f.accessible _ _ _).trans hr) ((f.accessible _ _ _).trans wd) h.small) ?_
  rintro u up ⟨u4,mu⟩
  obtain ⟨g,r⟩ := publish_ok (d:=d) (a:=a) sz h.big (bytes_frame f _ _ (by simp;omega))
  rw [← mu] at g r
  have fg := f.trans g (rs'':=[(sp-1400,sp+536),(d,d+96+n)]) (by simp)
  refine (leave s u sp ret up u4 hi retHi ((fg.accessible _ _ _).trans (accessible_mono _ hw
    (by omega) (by omega))) (h.spill.frame g (by simp [pushes];omega))
    ((fg.readLE _ _ (by simp;omega)).trans ra)).mono ?_
  rintro v ⟨v4,sv,m⟩
  exact ⟨v4,sv,by rw [m];exact fg,by rw [m];exact r⟩

theorem seed24 : Correct 24 0x20e630 := correct (final:=0x20e902) (by decide) both24 store24 ret24
theorem seed32 : Correct 32 0x214cd0 := correct (final:=0x214fa7) (by decide) both32 store32 ret32

end Sha.Seed
end HarnessX86.Process
