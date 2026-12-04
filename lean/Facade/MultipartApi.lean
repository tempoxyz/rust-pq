import Facade.Randomized
import Facade.Verify
open Aeneas Aeneas.Std Result
namespace slh_dsa

theorem multipart.join_single (parts : Slice (Slice U8)) (m : Slice U8)
    (h : parts.val.flatMap (·.val) = m.val) :
    multipart.join parts = multipart.join (Array.make 1#usize [m]).to_slice := by
  obtain ⟨a, ha, ea⟩ := _root_.slhdsa.spec_imp_exists
    (multipart.join_spec parts (by rw [h]; exact m.property))
  obtain ⟨b, hb, eb⟩ := _root_.slhdsa.spec_imp_exists
    (multipart.join_spec (Array.make 1#usize [m]).to_slice (by simp [Array.make]))
  rw [ha, hb]
  have eqv : a.val = b.val := by simpa [Array.make, ea, h] using eb.symm
  exact congrArg Result.ok (alloc.vec.Vec.ext a b eqv)

end slh_dsa
