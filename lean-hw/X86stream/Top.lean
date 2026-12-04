import X86stream.Prefix
import S512driver.Top
import S8driver.Top
open Aeneas Aeneas.Std Result
open ChainAvx2Rust (fullChunks remainder)
namespace slhdsa.X86.Stream

abbrev BlockPrefix (Word : Type) (block : Usize) :=
  Array Word 8#usize → Slice (Array U8 block) → Result (Slice (Array U8 block) × Array Word 8#usize)

abbrev BlockCompress (Word : Type) (block : Usize) :=
  Array Word 8#usize → Slice (Array U8 block) → Result (Array Word 8#usize)

/-- Both extracted continuations split, compress and pad in this order.
The two supplied operations capture the selected compression route. -/
def continueWith {Word : Type} {block size : Usize}
    (runPrefix : BlockPrefix Word block) (compress : BlockCompress Word block)
    (pad : Slice U8 → Usize → Result (alloc.vec.Vec U8))
    (digest : Array Word 8#usize → Result (Array U8 size))
    (state : Array Word 8#usize) (pre : Usize) (msg : Slice U8) : Result (Array U8 size) := do
  let (blocks, tail) ← ArmStreamRust.core.slice.Slice.as_chunks block msg
  let alignedBytes ← blocks.len * block
  let paddedPrefix ← pre + alignedBytes
  let (rest, afterPrefix) ← runPrefix state blocks
  let afterMessage ← compress afterPrefix rest
  let padding ← pad tail paddedPrefix
  let (finalBlocks, residue) ← ArmStreamRust.core.slice.Slice.as_chunks block padding.deref
  let empty ← core.slice.Slice.is_empty residue
  massert empty
  let final ← compress afterMessage finalBlocks
  digest final

/-- The padding function of the extracted x86 stream driver, which receives the
length of the already-compressed prefix as a `usize`. -/
theorem x86_pad256 (msg : Slice U8) (pre : Usize) (h : Room (pre.val + msg.length) 72) :
    X86StreamRust.sha256.pad msg pre ⦃ r =>
      bytes r.val = slhdsa.padFrom pre.val (bytes msg.val) ⦄ := by
  unfold X86StreamRust.sha256.pad
  rw [show X86StreamRust.sha256.pad_loop = slhdsa.sha256.pad_loop from rfl]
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

/-- The SHA-512 padding function of the extracted x86 stream driver (prefix length
as a `usize`). -/
theorem x86_pad512 (msg : Slice U8) (pre : Usize) (h : pre.val + msg.length + 144 ≤ Usize.max) :
    X86StreamRust.sha512.pad msg pre ⦃ r =>
      bytes r.val = slhdsa.S512.padFrom pre.val (bytes msg.val) ⦄ := by
  unfold X86StreamRust.sha512.pad
  rw [show X86StreamRust.sha512.pad_loop0 = slhdsa.sha512.pad_loop0 from rfl,
    show X86StreamRust.sha512.pad_loop1 = slhdsa.sha512.pad_loop1 from rfl]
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

theorem continued256With (runPrefix : BlockPrefix U32 64#usize) (compress : BlockCompress U32 64#usize)
    (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (prefixSpec : runPrefix st (fullChunks 64#usize msg) ⦃ tail out =>
      fold256 (slhdsa.wv out.val) tail.val = fold256 (slhdsa.wv st.val) (fullChunks 64#usize msg).val ⦄)
    (compressSpec : ∀ s b, compress s b ⦃ out => slhdsa.wv out.val = fold256 (slhdsa.wv s.val) b.val ⦄)
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    continueWith runPrefix compress X86StreamRust.sha256.pad slhdsa.sha256.digest st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ := by
  unfold continueWith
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
  have pad := x86_pad256 (remainder 64#usize msg) pos (by obtain ⟨h₁,h₂⟩ := space; constructor <;> omega)
  step with prefixSpec as ⟨tailBlocks,prefixState,hprefix⟩
  step with compressSpec prefixState tailBlocks as ⟨inter,hinter⟩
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
  step with compressSpec inter _ as ⟨final,hfinal⟩
  apply WP.spec_mono (slhdsa.digest_spec final)
  intro out serialized
  rw [serialized,hfinal,hinter,hprefix,stream256_padding _ pre.val msg padded data]

theorem continued512With (runPrefix : BlockPrefix U64 128#usize) (compress : BlockCompress U64 128#usize)
    (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (prefixSpec : runPrefix st (fullChunks 128#usize msg) ⦃ tail out =>
      fold512 (slhdsa.S512.wv out.val) tail.val = fold512 (slhdsa.S512.wv st.val) (fullChunks 128#usize msg).val ⦄)
    (compressSpec : ∀ s b, compress s b ⦃ out => slhdsa.S512.wv out.val = fold512 (slhdsa.S512.wv s.val) b.val ⦄)
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    continueWith runPrefix compress X86StreamRust.sha512.pad slhdsa.sha512.digest st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ := by
  unfold continueWith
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
  have pad := x86_pad512 (remainder 128#usize msg) pos (by omega)
  step with prefixSpec as ⟨tailBlocks,prefixState,hprefix⟩
  step with compressSpec prefixState tailBlocks as ⟨inter,hinter⟩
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
  step with compressSpec inter _ as ⟨final,hfinal⟩
  apply WP.spec_mono (slhdsa.S512.digest_spec final)
  intro out serialized
  rw [serialized,hfinal,hinter,hprefix,stream512_padding _ pre.val msg padded data]

theorem continued256 (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (groups : usesVector256 (fullChunks 64#usize msg) → groupSpec256 st (fullChunks 64#usize msg))
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    X86StreamRust.sha256.sha256_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ :=
  continued256With X86StreamRust.sha256.stream.prefix X86StreamRust.sha256.stream.remainder st pre msg
    (prefix256 st _ groups) remainder256 aligned space

theorem continued512 (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (groups : usesVector512 (fullChunks 128#usize msg) → groupSpec512 st (fullChunks 128#usize msg))
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    X86StreamRust.sha512.sha512_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ :=
  continued512With X86StreamRust.sha512.stream.prefix X86StreamRust.sha512.stream.remainder st pre msg
    (prefix512 st _ groups) remainder512 space


theorem short256 (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (short : msg.length < 1024)
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    X86StreamRust.sha256.sha256_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ := by
  apply continued256 st pre msg _ aligned space
  exact fun _ => Eight.prescheduled256 st _

theorem short512 (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (short : msg.length < 1024)
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    X86StreamRust.sha512.sha512_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ := by
  apply continued512 st pre msg _ space
  intro selected
  have required := selected.1
  rw [group_count] at required
  change 8 ≤ msg.length/128 at required
  omega


theorem fallback256 (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (fallback : X86StreamRust.vectorAvailable256 = false ∨ RcDispatchRust.sha = true)
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    X86StreamRust.sha256.sha256_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ := by
  apply continued256 st pre msg _ aligned space
  intro selected
  rcases selected with ⟨_,vector,dedicated⟩
  rcases fallback with noVector | shaNi <;> simp_all

theorem fallback512 (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (fallback : X86StreamRust.vectorAvailable512 = false)
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    X86StreamRust.sha512.sha512_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ := by
  apply continued512 st pre msg _ space
  intro selected
  obtain ⟨_,vector⟩ := selected
  simp_all

theorem stream256 (st : Array U32 8#usize) (pre : Usize) (msg : Slice U8)
    (aligned : pre.val%64=0) (space : Room (pre.val+msg.length) 72) :
    X86StreamRust.sha256.sha256_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.ser (slhdsa.hashFrom (slhdsa.wv st.val) (slhdsa.padFrom pre.val (bytes msg.val))) ⦄ :=
  continued256 st pre msg (fun _ => Eight.prescheduled256 st _) aligned space

theorem stream512 (st : Array U64 8#usize) (pre : Usize) (msg : Slice U8)
    (space : pre.val+msg.length+144 ≤ Usize.max) :
    X86StreamRust.sha512.sha512_from st pre msg ⦃ out =>
      bytes out.val = slhdsa.S512.ser (slhdsa.S512.hashFrom (slhdsa.S512.wv st.val) (slhdsa.S512.padFrom pre.val (bytes msg.val))) ⦄ :=
  continued512 st pre msg (fun _ => Eight512.prescheduled512 st _) space

end slhdsa.X86.Stream
