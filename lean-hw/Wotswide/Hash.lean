import Wotswide.Backend
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Wots.Wide

def coreAddress (a : WotsWideRust.address.Adrs) : slhdsa.address.Adrs :=
  ⟨a.layer,a.tree,a.typ,a.keypair,a.word2,a.word3⟩
def coreSeed {N} (s : WotsWideRust.hash.Seed N) : slhdsa.hash.Seed N := ⟨s.pk_seed,s.state,s.state512⟩


private theorem addExact (x y z : Usize) (numeric : x.val + y.val = z.val) :
    (x + y) = ok z := by
  obtain ⟨out,eq,value⟩ := spec_imp_exists (Usize.add_spec (x := x) (y := y) (by rw [numeric]; scalar_tac))
  rw [eq,UScalar.eq_of_val_eq (value.trans numeric)]

private theorem satAdd (x y z : Usize) (numeric : x.val + y.val = z.val) :
    core.num.Usize.saturating_add x y = z :=
  UScalar.eq_of_val_eq ((usize_saturating_add_val x y (by rw [numeric]; scalar_tac)).trans numeric)

private theorem satMul (x y z : Usize) (numeric : x.val * y.val = z.val) :
    core.num.Usize.saturating_mul x y = z :=
  UScalar.eq_of_val_eq ((usize_saturating_mul_val x y (by rw [numeric]; scalar_tac)).trans numeric)

private theorem mulExact (x y z : Usize) (numeric : x.val * y.val = z.val) :
    (x * y) = ok z := by
  obtain ⟨out,eq,value⟩ := spec_imp_exists (Usize.mul_spec (x := x) (y := y) (by rw [numeric]; scalar_tac))
  rw [eq,UScalar.eq_of_val_eq (value.trans numeric)]

theorem thash_eq {N : Usize} (seed : WotsWideRust.hash.Seed N) (a : WotsWideRust.address.Adrs)
    (b : Slice (Array U8 64#usize)) (width : NOk N) (size : b.length = 2*N.val+3) :
    WotsWideRust.hash.thash_values seed a b = hash.thash_values (coreSeed seed) (coreAddress a) b := by
  have adr : WotsWideRust.address.Adrs.compress a = address.Adrs.compress (coreAddress a) := rfl
  have fill0 : WotsWideRust.hash.thash_values_loop0 = hash.thash_values_loop0 := rfl
  have fill2 : WotsWideRust.hash.thash_values_loop2 = hash.thash_values_loop2 := rfl
  have trunc : WotsWideRust.hash.trunc = hash.trunc := rfl
  have trunc512 : WotsWideRust.hash.trunc512 = hash.trunc512 := rfl
  have setByte : WotsWideRust.util.set_byte = _root_.slhdsa.util.set_byte := rfl
  have bitLen : WotsWideRust.hash.bit_len = hash.bit_len := rfl
  unfold WotsWideRust.hash.thash_values hash.thash_values
  rw [adr,fill0,fill2,trunc,trunc512,setByte,bitLen]
  rcases width with h|h|h
  · have w : N = 16#usize := UScalar.eq_of_val_eq h
    subst N
    have l : b.len = 35#usize := UScalar.eq_of_val_eq (by simpa using size)
    have calcLen : core.num.Usize.saturating_mul 16#usize 35#usize = 560#usize := satMul _ _ _ rfl
    have calcMsg : core.num.Usize.saturating_add 560#usize 22#usize = 582#usize := satAdd _ _ _ rfl
    have align : core.num.Usize.saturating_add 582#usize 72#usize = 654#usize := satAdd _ _ _ rfl
    have div : (654#usize / 64#usize) = ok 10#usize := by rfl
    have mul : core.num.Usize.saturating_mul 10#usize 64#usize = 640#usize := satMul _ _ _ rfl
    simp only [l,calcLen,calcMsg,align,div,mul,lift,bind_ok,ite_true,coreSeed,
      same256 _ 640#usize _ (by decide) (by decide)]
  · have w : N = 24#usize := UScalar.eq_of_val_eq h
    subst N
    have l : b.len = 51#usize := UScalar.eq_of_val_eq (by simpa using size)
    have calcLen : core.num.Usize.saturating_mul 24#usize 51#usize = 1224#usize := satMul _ _ _ rfl
    have calcMsg : core.num.Usize.saturating_add 1224#usize 22#usize = 1246#usize := satAdd _ _ _ rfl
    have align : core.num.Usize.saturating_add 1246#usize 144#usize = 1390#usize := satAdd _ _ _ rfl
    have div : (1390#usize / 128#usize) = ok 10#usize := by rfl
    have mul : core.num.Usize.saturating_mul 10#usize 128#usize = 1280#usize := satMul _ _ _ rfl
    simp only [l,calcLen,calcMsg,align,div,mul,lift,bind_ok,show 24#usize ≠ 16#usize by decide,ite_false,coreSeed,
      same512 _ 1280#usize _ (by decide) (by decide)]
  · have w : N = 32#usize := UScalar.eq_of_val_eq h
    subst N
    have l : b.len = 67#usize := UScalar.eq_of_val_eq (by simpa using size)
    have calcLen : core.num.Usize.saturating_mul 32#usize 67#usize = 2144#usize := satMul _ _ _ rfl
    have calcMsg : core.num.Usize.saturating_add 2144#usize 22#usize = 2166#usize := satAdd _ _ _ rfl
    have align : core.num.Usize.saturating_add 2166#usize 144#usize = 2310#usize := satAdd _ _ _ rfl
    have div : (2310#usize / 128#usize) = ok 18#usize := by rfl
    have mul : core.num.Usize.saturating_mul 18#usize 128#usize = 2304#usize := satMul _ _ _ rfl
    simp only [l,calcLen,calcMsg,align,div,mul,lift,bind_ok,show 32#usize ≠ 16#usize by decide,ite_false,coreSeed,
      same512 _ 2304#usize _ (by decide) (by decide)]

end slhdsa.X86.Wots.Wide
