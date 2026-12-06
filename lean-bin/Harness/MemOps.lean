/-
The harness's `memset` and `memcpy` (musl 1.2.5, linked unmodified; `elf-harness/build.rs`), by
contract.

`MemsetOk` and `MemcpyOk` are ProofLib's standard contracts at the ELF's addresses.
arm64-semantics' `VerifiedLibraries.Musl` proves them from the routines' words
(`stdMemset_ok_of_hasWords`, `stdMemcpy_ok_of_hasWords`); until that library builds here they
are hypotheses of the theorems that call the routines, never axioms.
-/
import Harness.Text
import ProofLib.StdStartup.MemOps

namespace Harness.MemOps
open Arm64 ProofLib ProofLib.StdStartup

/-- `memset` is at `0x22f780`. -/
/-- `memset` at `a` in `prog`. -/
abbrev MemsetOkG (prog : Program) (a : BitVec 64) : Prop := subroutine_ok prog a stdMemsetSpec

/-- `memcpy` at `a` in `prog`. -/
abbrev MemcpyOkG (prog : Program) (a : BitVec 64) : Prop := subroutine_ok prog a stdMemcpySpec

abbrev MemsetOk : Prop := subroutine_ok Harness.Text.textProg 0x22f780#64 stdMemsetSpec

/-- `memcpy` is at `0x22f5f0`. -/
abbrev MemcpyOk : Prop := subroutine_ok Harness.Text.textProg 0x22f5f0#64 stdMemcpySpec

theorem call_memsetG {prog : Program} {a : BitVec 64} (hms : MemsetOkG prog a) (s : State) (dst : BitVec 64) (b : BitVec 8) (len : Nat)
    (hlen : len < 2 ^ 64) (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = a) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst)
    (hx1 : (s.readReg32 .x1).truncate 8 = b) (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 len)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP prog target sf ((dst ↦ₛ List.replicate len b) ∗ F) post) :
    SepWP prog target s (memRegion dst len ∗ F) post := by
  refine SepWP.call_subroutine_frame hms (x := (dst, b, len)) (F := F) hpc hrun hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [stdMemsetSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [stdMemsetSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [stdMemsetSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [stdMemsetSpec, sepConj_assoc]
    exact SepWP.pure_elim fun ⟨hx0', _⟩ => hnext sf hpc' hrun' hal' hsp' hcs hx0'

theorem call_memset (hms : MemsetOk) (s : State) (dst : BitVec 64) (b : BitVec 8) (len : Nat)
    (hlen : len < 2 ^ 64) (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f780#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst)
    (hx1 : (s.readReg32 .x1).truncate 8 = b) (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 len)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ List.replicate len b) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst len ∗ F) post :=
  call_memsetG hms s dst b len hlen F ret target post hpc hrun hal hlr hx0 hx1 hx2 hnext

theorem call_memcpyG {prog : Program} {a : BitVec 64} (hmc : MemcpyOkG prog a) (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = a) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst bs.length ∗ (src ↦ₛ bs) ∗ F) post := by
  refine SepWP.call_subroutine_frame hmc (x := (dst, src, bs)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [stdMemcpySpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [stdMemcpySpec, sepConj_assoc]
    exact SepWP.pure_elim fun ⟨hx0', _⟩ => hnext sf hpc' hrun' hal' hsp' hcs hx0'

theorem call_memcpy (hmc : MemcpyOk) (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f5f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP Harness.Text.textProg target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (memRegion dst bs.length ∗ (src ↦ₛ bs) ∗ F) post :=
  call_memcpyG hmc s dst src bs hlen F ret target post hpc hrun hal hlr hx0 hx1 hx2 hnext

end Harness.MemOps
