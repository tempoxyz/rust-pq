import Harness.Keep

namespace Harness.Sha2.Signing
open Arm64

/-- The signer also uses x29 for a live loop value. -/
theorem saved {s t : State} (h : CalleeSavedPreserved s t) :
    KeepRegsV [19#5,20#5,21#5,22#5,23#5,24#5,25#5,26#5,27#5,28#5,29#5] s t := by
  obtain ⟨c19,c20,c21,c22,c23,c24,c25,c26,c27,c28,fp,v⟩ := h
  refine ⟨fun r hr => ?_,trivial,v⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

end Harness.Sha2.Signing
