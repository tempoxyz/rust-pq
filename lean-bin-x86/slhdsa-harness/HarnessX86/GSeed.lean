import HarnessX86.GConfig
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

/-- Frame of the linked out-of-line seed initializers, at caller RSP. -/
theorem seed_call (fn : Seed.Correct n i) (s t : State) (sp d a ret : Nat)
    (pc : t.rip=BitVec.ofNat 64 i) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d) (h6 : t.regs 6=BitVec.ofNat 64 a)
    (mt : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (lo : 0x227db0≤sp-1944) (hi : sp≤2^47) (al : sp%16=0) (hr : ret<2^47)
    (hd : d+96+n≤2^47) (ha : a+n≤2^47)
    (na : sp≤a ∨ a+n≤sp-1944) (nd : sp≤d ∨ d+96+n≤sp-1944) (ne : a+n≤d ∨ d+96+n≤a)
    (hw : s.mem.accessible (sp-1944) 1944 true)
    (wd : s.mem.accessible d (96+n) true) (ra : s.mem.accessible a n false) (c : Constants s.mem) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-1944,sp),(d,d+96+n)] ∧ Seed.Cached u.mem d n (outBytes s.mem a n) := by
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have eq : sp-544+536=sp-8 := by omega
  refine (fn t (sp-544) d a ret pc (by rw [eq,h4]) h7 h6 (by omega) (by omega) (by omega)
    hd ha (by omega) (by omega) ne
    ((f.accessible _ _ _).trans (by rw [Nat.sub_sub];exact hw))
    ((f.accessible _ _ _).trans wd) ((f.accessible _ _ _).trans ra) (c.pass f (by simp;omega))
    hr (by rw [eq,mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])).mono ?_
  rintro u ⟨u4,gu,fu,cache⟩
  rw [bytes_frame f _ _ (by simp;omega)] at cache
  exact ⟨by rw [u4,Nat.sub_add_cancel (by omega)],gu,f.trans fu (by simp;intros;omega),cache⟩

def Regs (k : Variant) (s : State) (sp d h : Nat) :=
  s.regs 4=BitVec.ofNat 64 (sp+k.frame-8) ∧ s.regs 7=BitVec.ofNat 64 d ∧
  s.regs 6=BitVec.ofNat 64 h ∧ s.regs 2=BitVec.ofNat 64 (sp+k.frame) ∧
  s.regs 1=BitVec.ofNat 64 (sp+k.gap) ∧ s.regs 8=BitVec.ofNat 64 (sp+k.gap+128)

def savedMem (k : Variant) (s : State) (sp : Nat) := spill s (sp+k.frame-56) pushes

def persist (k : Variant) (sp : Nat) (t : State) :=
  t.regs 14=BitVec.ofNat 64 (sp+k.gap) ∧
    if k.n=16 then t.regs 3=BitVec.ofNat 64 (sp+k.frame) else
      t.regs 3=BitVec.ofNat 64 (sp+k.gap+128) ∧ t.regs 15=BitVec.ofNat 64 (sp+k.frame)

def Start (k : Variant) :=
  ∀ (s : State) (sp : Nat) (p : Spec.Params) (pk : Bytes), Space k sp s.mem →
    s.rip=BitVec.ofNat 64 k.entry → Regs k s sp p.d p.hp →
    1≤p.d → p.d≤22 → p.hp≤9 → outBytes s.mem (src+2*k.n) k.n=pk →
    ReachesRet image (BitVec.ofNat 64 k.node.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ X.Regs (args k sp p) t 0 p.hp ∧ persist k sp t ∧
      ∃ m : Memory, t.mem=m.writeLE (sp-8) 8 k.nodeRet ∧
        MemFrame (savedMem k s sp) m [(sp-1944,sp+k.frame-56)] ∧
        m.readLE sp 4=p.d-1 ∧ Seed.Cached m (sp+k.seed) k.n pk ∧
        (k.n=16 → m.readLE (sp+24) 8=sp+k.gap+128)

theorem savedFrame (k : Variant) (s : State) (sp : Nat) :
    MemFrame s.mem (savedMem k s sp) [(sp+k.frame-56,sp+k.frame-56+48)] :=
  spill_frame _ _ _

end Sha.Gen
end HarnessX86.Process
