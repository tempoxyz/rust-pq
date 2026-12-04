import Armstream.Funs
import Slhdsa.Proofs.Hash
import Streamround.Blocks
open Aeneas Aeneas.Std Result
open ChainAvx2Rust (fullChunks remainder)
namespace slhdsa.PlatformStream
open X86.Stream

theorem bulk256 (st : Array U32 8#usize) (blocks : Slice (Array U8 64#usize)) :
    ArmStreamRust.sha2.sha256.compress256 st blocks ⦃ out =>
      slhdsa.wv out.val = fold256 (slhdsa.wv st.val) blocks.val ⦄ := by
  unfold ArmStreamRust.sha2.sha256.compress256
  generalize blocks.val = bs
  induction bs generalizing st with
  | nil => exact (WP.spec_ok st).mpr rfl
  | cons b bs ih =>
    simp only [List.foldlM_cons,bind_tc_eq]
    apply WP.spec_bind (slhdsa.compress_portable_spec st b.to_slice 0#usize (by simp))
    intro next hash
    apply WP.spec_mono (ih next)
    intro out eq
    simpa only [fold256,List.foldl_cons,hash,Array.val_to_slice,show (0#usize).val=0 by rfl,List.drop_zero,
      List.take_of_length_le (show (bytes b.val).length ≤ 64 by simp)] using eq

/-- The padding function of the extracted Arm stream driver, which receives the
length of the already-compressed prefix as a `usize`. -/
theorem arm_pad256 (msg : Slice U8) (pre : Usize) (h : Room (pre.val + msg.length) 72) :
    ArmStreamRust.sha256.pad msg pre ⦃ r =>
      bytes r.val = slhdsa.padFrom pre.val (bytes msg.val) ⦄ := by
  unfold ArmStreamRust.sha256.pad
  rw [show ArmStreamRust.sha256.pad_loop = slhdsa.sha256.pad_loop from rfl]
  obtain ⟨h1, h2⟩ := h
  step with slhdsa.extend_from_slice_u8_spec as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  have hp1l : p1.length = msg.length + 1 := by
    simp [alloc.vec.Vec.length, hp1, hp]
  step with slhdsa.pad_loop_spec as ⟨p2, hp2⟩
  have hp2l : p2.length = msg.length + 1 + (120 - (msg.length + 1) % 64) % 64 := by
    simp only [alloc.vec.Vec.length] at hp1l ⊢
    simp [hp2, hp1l]
  have hp2v : p2.val.length ≤ msg.length + 64 := by
    simp only [alloc.vec.Vec.length] at hp2l; omega
  have hz : (120 - p1.length % 64) % 64 = (119 - msg.length % 64) % 64 := by omega
  have hval : bytes p2.val = bytes msg.val ++ [0x80#8] ++
      List.replicate ((119 - msg.length % 64) % 64) 0#8 := by
    rw [hp2, hp1, hp, hz]
    simp [bytes]
  clear hp2 hp1 hp hp1l hp2l hz
  step*
  all_goals try (simp only [List.length_append, List.length_cons, List.length_nil, *]; scalar_tac)
  have hb : bitlen.bv.toNat = 8 * (pre.val + msg.length) := by
    have : bitlen.val = 8 * (pre.val + msg.length) := by simp [*]; scalar_tac
    exact this
  have ht : Spec.toByte (8 * (pre.val + msg.length)) 8 =
      [i4.bv, i6.bv, i8.bv, i10.bv, i12.bv, i14.bv, i16.bv, i17.bv] := by
    rw [← hb, slhdsa.toByte8]
    simp [*]
  simp only [slhdsa.padFrom, bytes_length, ht, ← hval]
  simp [*, bytes]

/-- The extracted Arm stream driver, including the actual padding and digest functions,
matches the FIPS continued hash under the external compression contract. -/
theorem arm256_from (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    ArmStreamRust.sha256.sha256_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ := by
  unfold ArmStreamRust.sha256.sha256_from
  simp only [ArmStreamRust.core.slice.Slice.as_chunks,show (64#usize).val ≠ 0 by decide,ite_false,bind_tc_eq,bind_ok]
  have count := group_count (n := 64#usize) msg
  have tail := tail_size (n := 64#usize) msg
  change (fullChunks 64#usize msg).length = msg.length/64 at count
  change (remainder 64#usize msg).length = msg.length%64 at tail
  have limit : pre.val+msg.length ≤ Usize.max := by obtain ⟨cap,_⟩ := space; omega
  step as ⟨offset,hOff⟩
  all_goals try (change (fullChunks 64#usize msg).length * 64 ≤ _; omega)
  have offsetEq : offset.val = msg.length/64*64 := by rw [hOff]; change (fullChunks 64#usize msg).length * 64 = _; rw [count]
  step as ⟨pos,hPos⟩
  all_goals try omega
  have pad := arm_pad256 (remainder 64#usize msg) pos (by obtain ⟨h₁,h₂⟩ := space; constructor <;> omega)
  have digestEq : ArmStreamRust.sha256.digest = slhdsa.sha256.digest := rfl
  rw [digestEq]
  step with bulk256 st _ as ⟨inter,hinter⟩
  step with pad as ⟨padding,hpad⟩
  let padded := alloc.vec.Vec.deref padding
  have data : bytes padded.val = slhdsa.padFrom (pre.val+msg.length/64*64) (bytes (remainder 64#usize msg).val) := by
    rw [← offsetEq,← hPos]; simpa only [padded,vec_deref_val] using hpad
  have multiple := slhdsa.padFrom_length (pre.val+msg.length/64*64) (bytes (remainder 64#usize msg).val)
  rw [← data] at multiple
  have empty : core.slice.Slice.is_empty (remainder 64#usize padded) = ok true := by
    have len := tail_size (n := 64#usize) padded
    have align : padded.length % (64#usize).val = 0 := by simpa [Slice.length] using multiple
    unfold core.slice.Slice.is_empty
    rw [len,align]; rfl
  rw [empty]
  simp only [bind_ok,massert,ite_true]
  step with bulk256 inter _ as ⟨final,hfinal⟩
  apply WP.spec_mono (slhdsa.digest_spec final)
  intro out serialized
  rw [serialized,hfinal,hinter,stream256_padding _ pre.val msg padded data]

theorem bulk512 (st : Array U64 8#usize) (blocks : Slice (Array U8 128#usize)) :
    ArmStreamRust.sha2.sha512.compress512 st blocks ⦃ out =>
      slhdsa.S512.wv out.val = fold512 (slhdsa.S512.wv st.val) blocks.val ⦄ := by
  unfold ArmStreamRust.sha2.sha512.compress512
  generalize blocks.val = bs
  induction bs generalizing st with
  | nil => exact (WP.spec_ok st).mpr rfl
  | cons b bs ih =>
    simp only [List.foldlM_cons,bind_tc_eq]
    apply WP.spec_bind (slhdsa.S512.compress_portable_spec st b.to_slice 0#usize (by simp))
    intro next hash
    apply WP.spec_mono (ih next)
    intro out eq
    simpa only [fold512,List.foldl_cons,hash,Array.val_to_slice,show (0#usize).val=0 by rfl,List.drop_zero,
      List.take_of_length_le (show (bytes b.val).length ≤ 128 by simp)] using eq

/-- The SHA-512 padding function of the extracted Arm stream driver (prefix length
as a `usize`). -/
theorem arm_pad512 (msg : Slice U8) (pre : Usize) (h : pre.val + msg.length + 144 ≤ Usize.max) :
    ArmStreamRust.sha512.pad msg pre ⦃ r =>
      bytes r.val = slhdsa.S512.padFrom pre.val (bytes msg.val) ⦄ := by
  unfold ArmStreamRust.sha512.pad
  rw [show ArmStreamRust.sha512.pad_loop0 = slhdsa.sha512.pad_loop0 from rfl,
    show ArmStreamRust.sha512.pad_loop1 = slhdsa.sha512.pad_loop1 from rfl]
  step with slhdsa.extend_from_slice_u8_spec as ⟨p, hp⟩
  step as ⟨p1, hp1⟩
  have hp1l : p1.length = msg.length + 1 := by
    simp [alloc.vec.Vec.length, hp1, hp]
  step with slhdsa.S512.pad_loop0_spec as ⟨p2, hp2⟩
  have hp2l : p2.length = msg.length + 1 + (240 - (msg.length + 1) % 128) % 128 := by
    simp only [alloc.vec.Vec.length] at hp1l ⊢
    simp [hp2, hp1l]
  have hp2v : p2.length ≤ msg.length + 128 := by omega
  have hz : (240 - p1.length % 128) % 128 = (239 - msg.length % 128) % 128 := by omega
  have hval : bytes p2.val = bytes msg.val ++ [0x80#8] ++
      List.replicate ((239 - msg.length % 128) % 128) 0#8 := by
    rw [hp2, hp1, hp, hz]
    simp [bytes]
  clear hp2 hp1 hp hp1l hp2l hz
  have hmax : Usize.max ≤ 18446744073709551615 := slhdsa.S512.usize_max_le
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = pre.val + msg.length := by simp [hi2, hi1]; scalar_tac
  step as ⟨bitlen, hb⟩
  have hbv : bitlen.val = 8 * (pre.val + msg.length) := by scalar_tac
  have hfin := slhdsa.S512.pad_loop1_spec p2 p2 bitlen 0#u32 (by scalar_tac) (by simp) (by simp)
  step with hfin as ⟨r, hr⟩
  simp only [slhdsa.S512.padFrom, bytes_length, hr, hval, hbv]

/-- The extracted Arm stream driver, including the actual padding and digest functions,
matches the FIPS continued hash under the external compression contract. -/
theorem arm512_from (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    ArmStreamRust.sha512.sha512_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ := by
  unfold ArmStreamRust.sha512.sha512_from
  simp only [ArmStreamRust.core.slice.Slice.as_chunks,show (128#usize).val ≠ 0 by decide,ite_false,bind_tc_eq,bind_ok]
  have count := group_count (n := 128#usize) msg
  have tail := tail_size (n := 128#usize) msg
  change (fullChunks 128#usize msg).length = msg.length/128 at count
  change (remainder 128#usize msg).length = msg.length%128 at tail
  have limit : pre.val+msg.length ≤ Usize.max := by omega
  step as ⟨offset,hOff⟩
  all_goals try (change (fullChunks 128#usize msg).length * 128 ≤ _; omega)
  have offsetEq : offset.val = msg.length/128*128 := by rw [hOff]; change (fullChunks 128#usize msg).length * 128 = _; rw [count]
  step as ⟨pos,hPos⟩
  all_goals try omega
  have pad := arm_pad512 (remainder 128#usize msg) pos (by omega)
  have digestEq : ArmStreamRust.sha512.digest = slhdsa.sha512.digest := rfl
  rw [digestEq]
  step with bulk512 st _ as ⟨inter,hinter⟩
  step with pad as ⟨padding,hpad⟩
  let padded := alloc.vec.Vec.deref padding
  have data : bytes padded.val = slhdsa.S512.padFrom (pre.val+msg.length/128*128) (bytes (remainder 128#usize msg).val) := by
    rw [← offsetEq,← hPos]; simpa only [padded,vec_deref_val] using hpad
  have multiple := slhdsa.S512.padFrom_length (pre.val+msg.length/128*128) (bytes (remainder 128#usize msg).val)
  rw [← data] at multiple
  have empty : core.slice.Slice.is_empty (remainder 128#usize padded) = ok true := by
    have len := tail_size (n := 128#usize) padded
    have align : padded.length % (128#usize).val = 0 := by simpa [Slice.length] using multiple
    unfold core.slice.Slice.is_empty
    rw [len,align]; rfl
  rw [empty]
  simp only [bind_ok,massert,ite_true]
  step with bulk512 inter _ as ⟨final,hfinal⟩
  apply WP.spec_mono (slhdsa.S512.digest_spec final)
  intro out serialized
  rw [serialized,hfinal,hinter,stream512_padding _ pre.val msg padded data]
theorem arm512_block (st : Array U64 8#usize) (data : Slice U8) (off : Usize)
    (room : off.val+128 ≤ data.length) :
    ArmStreamRust.sha512.compress st data off ⦃ out =>
      S512.wv out.val = Spec.SHA512.compress (S512.wv st.val) (((bytes data.val).drop off.val).take 128) ⦄ := by
  unfold ArmStreamRust.sha512.compress
  step as ⟨tail,ht,lt⟩
  all_goals try omega
  step as ⟨part,hp,lp⟩
  all_goals try omega
  have size : part.len = 128#usize := by scalar_tac
  simp only [core.array.TryFromSharedArraySlice.try_from,size,dif_pos trivial,
    core.result.Result.unwrap,ArmStreamRust.core.slice.raw.from_ref,bind_tc_eq,bind_ok]
  apply WP.spec_mono (bulk512 st _)
  intro out eq
  simpa [fold512,hp,ht,bytes,List.slice,List.map_drop,List.map_take] using eq

end slhdsa.PlatformStream
