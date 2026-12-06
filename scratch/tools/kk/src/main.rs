use core::arch::x86_64::*;
use std::hint::black_box;
type V = __m512i;
const RC: [u64; 24] = [0x0000000000000001,0x0000000000008082,0x800000000000808a,0x8000000080008000,0x000000000000808b,0x0000000080000001,0x8000000080008081,0x8000000000008009,0x000000000000008a,0x0000000000000088,0x0000000080008009,0x000000008000000a,0x000000008000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x000000000000800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x0000000080000001,0x8000000080008008];
#[inline(always)]
unsafe fn x3(a: V, b: V, c: V) -> V { _mm512_ternarylogic_epi64::<0x96>(a, b, c) }
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn v0(mut a: [V; 25], rc: u64) -> [V; 25] {
    let c = [x3(a[0], a[5], x3(a[10], a[15], a[20])),x3(a[1], a[6], x3(a[11], a[16], a[21])),x3(a[2], a[7], x3(a[12], a[17], a[22])),x3(a[3], a[8], x3(a[13], a[18], a[23])),x3(a[4], a[9], x3(a[14], a[19], a[24]))];
    let d = [_mm512_xor_si512(c[4], _mm512_rol_epi64::<1>(c[1])),_mm512_xor_si512(c[0], _mm512_rol_epi64::<1>(c[2])),_mm512_xor_si512(c[1], _mm512_rol_epi64::<1>(c[3])),_mm512_xor_si512(c[2], _mm512_rol_epi64::<1>(c[4])),_mm512_xor_si512(c[3], _mm512_rol_epi64::<1>(c[0]))];
    let b = [_mm512_rol_epi64::<0>(_mm512_xor_si512(a[0], d[0])),_mm512_rol_epi64::<44>(_mm512_xor_si512(a[6], d[1])),_mm512_rol_epi64::<43>(_mm512_xor_si512(a[12], d[2])),_mm512_rol_epi64::<21>(_mm512_xor_si512(a[18], d[3])),_mm512_rol_epi64::<14>(_mm512_xor_si512(a[24], d[4])),_mm512_rol_epi64::<28>(_mm512_xor_si512(a[3], d[3])),_mm512_rol_epi64::<20>(_mm512_xor_si512(a[9], d[4])),_mm512_rol_epi64::<3>(_mm512_xor_si512(a[10], d[0])),_mm512_rol_epi64::<45>(_mm512_xor_si512(a[16], d[1])),_mm512_rol_epi64::<61>(_mm512_xor_si512(a[22], d[2])),_mm512_rol_epi64::<1>(_mm512_xor_si512(a[1], d[1])),_mm512_rol_epi64::<6>(_mm512_xor_si512(a[7], d[2])),_mm512_rol_epi64::<25>(_mm512_xor_si512(a[13], d[3])),_mm512_rol_epi64::<8>(_mm512_xor_si512(a[19], d[4])),_mm512_rol_epi64::<18>(_mm512_xor_si512(a[20], d[0])),_mm512_rol_epi64::<27>(_mm512_xor_si512(a[4], d[4])),_mm512_rol_epi64::<36>(_mm512_xor_si512(a[5], d[0])),_mm512_rol_epi64::<10>(_mm512_xor_si512(a[11], d[1])),_mm512_rol_epi64::<15>(_mm512_xor_si512(a[17], d[2])),_mm512_rol_epi64::<56>(_mm512_xor_si512(a[23], d[3])),_mm512_rol_epi64::<62>(_mm512_xor_si512(a[2], d[2])),_mm512_rol_epi64::<55>(_mm512_xor_si512(a[8], d[3])),_mm512_rol_epi64::<39>(_mm512_xor_si512(a[14], d[4])),_mm512_rol_epi64::<41>(_mm512_xor_si512(a[15], d[0])),_mm512_rol_epi64::<2>(_mm512_xor_si512(a[21], d[1]))];
    a[0] = _mm512_ternarylogic_epi64::<0xd2>(b[0], b[1], b[2]);
    a[1] = _mm512_ternarylogic_epi64::<0xd2>(b[1], b[2], b[3]);
    a[2] = _mm512_ternarylogic_epi64::<0xd2>(b[2], b[3], b[4]);
    a[3] = _mm512_ternarylogic_epi64::<0xd2>(b[3], b[4], b[0]);
    a[4] = _mm512_ternarylogic_epi64::<0xd2>(b[4], b[0], b[1]);
    a[5] = _mm512_ternarylogic_epi64::<0xd2>(b[5], b[6], b[7]);
    a[6] = _mm512_ternarylogic_epi64::<0xd2>(b[6], b[7], b[8]);
    a[7] = _mm512_ternarylogic_epi64::<0xd2>(b[7], b[8], b[9]);
    a[8] = _mm512_ternarylogic_epi64::<0xd2>(b[8], b[9], b[5]);
    a[9] = _mm512_ternarylogic_epi64::<0xd2>(b[9], b[5], b[6]);
    a[10] = _mm512_ternarylogic_epi64::<0xd2>(b[10], b[11], b[12]);
    a[11] = _mm512_ternarylogic_epi64::<0xd2>(b[11], b[12], b[13]);
    a[12] = _mm512_ternarylogic_epi64::<0xd2>(b[12], b[13], b[14]);
    a[13] = _mm512_ternarylogic_epi64::<0xd2>(b[13], b[14], b[10]);
    a[14] = _mm512_ternarylogic_epi64::<0xd2>(b[14], b[10], b[11]);
    a[15] = _mm512_ternarylogic_epi64::<0xd2>(b[15], b[16], b[17]);
    a[16] = _mm512_ternarylogic_epi64::<0xd2>(b[16], b[17], b[18]);
    a[17] = _mm512_ternarylogic_epi64::<0xd2>(b[17], b[18], b[19]);
    a[18] = _mm512_ternarylogic_epi64::<0xd2>(b[18], b[19], b[15]);
    a[19] = _mm512_ternarylogic_epi64::<0xd2>(b[19], b[15], b[16]);
    a[20] = _mm512_ternarylogic_epi64::<0xd2>(b[20], b[21], b[22]);
    a[21] = _mm512_ternarylogic_epi64::<0xd2>(b[21], b[22], b[23]);
    a[22] = _mm512_ternarylogic_epi64::<0xd2>(b[22], b[23], b[24]);
    a[23] = _mm512_ternarylogic_epi64::<0xd2>(b[23], b[24], b[20]);
    a[24] = _mm512_ternarylogic_epi64::<0xd2>(b[24], b[20], b[21]);
    a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
    a
}
#[target_feature(enable = "avx512f")]
#[inline(never)]
unsafe fn permute_v0(words: &mut [[u64; 8]; 25]) {
    let mut a: [V; 25] = core::mem::transmute(*words);
    for &rc in &RC { a = v0(a, rc); }
    *words = core::mem::transmute::<[V; 25], [[u64; 8]; 25]>(a);
}
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn v3(mut a: [V; 25], rc: u64) -> [V; 25] {
    let c = [_mm512_xor_si512(_mm512_xor_si512(a[0], a[5]), _mm512_xor_si512(_mm512_xor_si512(a[10], a[15]), a[20])),_mm512_xor_si512(_mm512_xor_si512(a[1], a[6]), _mm512_xor_si512(_mm512_xor_si512(a[11], a[16]), a[21])),_mm512_xor_si512(_mm512_xor_si512(a[2], a[7]), _mm512_xor_si512(_mm512_xor_si512(a[12], a[17]), a[22])),_mm512_xor_si512(_mm512_xor_si512(a[3], a[8]), _mm512_xor_si512(_mm512_xor_si512(a[13], a[18]), a[23])),_mm512_xor_si512(_mm512_xor_si512(a[4], a[9]), _mm512_xor_si512(_mm512_xor_si512(a[14], a[19]), a[24]))];
    let d = [_mm512_xor_si512(c[4], _mm512_rol_epi64::<1>(c[1])),_mm512_xor_si512(c[0], _mm512_rol_epi64::<1>(c[2])),_mm512_xor_si512(c[1], _mm512_rol_epi64::<1>(c[3])),_mm512_xor_si512(c[2], _mm512_rol_epi64::<1>(c[4])),_mm512_xor_si512(c[3], _mm512_rol_epi64::<1>(c[0]))];
    let b = [_mm512_rol_epi64::<0>(_mm512_xor_si512(a[0], d[0])),_mm512_rol_epi64::<44>(_mm512_xor_si512(a[6], d[1])),_mm512_rol_epi64::<43>(_mm512_xor_si512(a[12], d[2])),_mm512_rol_epi64::<21>(_mm512_xor_si512(a[18], d[3])),_mm512_rol_epi64::<14>(_mm512_xor_si512(a[24], d[4])),_mm512_rol_epi64::<28>(_mm512_xor_si512(a[3], d[3])),_mm512_rol_epi64::<20>(_mm512_xor_si512(a[9], d[4])),_mm512_rol_epi64::<3>(_mm512_xor_si512(a[10], d[0])),_mm512_rol_epi64::<45>(_mm512_xor_si512(a[16], d[1])),_mm512_rol_epi64::<61>(_mm512_xor_si512(a[22], d[2])),_mm512_rol_epi64::<1>(_mm512_xor_si512(a[1], d[1])),_mm512_rol_epi64::<6>(_mm512_xor_si512(a[7], d[2])),_mm512_rol_epi64::<25>(_mm512_xor_si512(a[13], d[3])),_mm512_rol_epi64::<8>(_mm512_xor_si512(a[19], d[4])),_mm512_rol_epi64::<18>(_mm512_xor_si512(a[20], d[0])),_mm512_rol_epi64::<27>(_mm512_xor_si512(a[4], d[4])),_mm512_rol_epi64::<36>(_mm512_xor_si512(a[5], d[0])),_mm512_rol_epi64::<10>(_mm512_xor_si512(a[11], d[1])),_mm512_rol_epi64::<15>(_mm512_xor_si512(a[17], d[2])),_mm512_rol_epi64::<56>(_mm512_xor_si512(a[23], d[3])),_mm512_rol_epi64::<62>(_mm512_xor_si512(a[2], d[2])),_mm512_rol_epi64::<55>(_mm512_xor_si512(a[8], d[3])),_mm512_rol_epi64::<39>(_mm512_xor_si512(a[14], d[4])),_mm512_rol_epi64::<41>(_mm512_xor_si512(a[15], d[0])),_mm512_rol_epi64::<2>(_mm512_xor_si512(a[21], d[1]))];
    a[0] = _mm512_ternarylogic_epi64::<0xd2>(b[0], b[1], b[2]);
    a[1] = _mm512_ternarylogic_epi64::<0xd2>(b[1], b[2], b[3]);
    a[2] = _mm512_ternarylogic_epi64::<0xd2>(b[2], b[3], b[4]);
    a[3] = _mm512_ternarylogic_epi64::<0xd2>(b[3], b[4], b[0]);
    a[4] = _mm512_ternarylogic_epi64::<0xd2>(b[4], b[0], b[1]);
    a[5] = _mm512_ternarylogic_epi64::<0xd2>(b[5], b[6], b[7]);
    a[6] = _mm512_ternarylogic_epi64::<0xd2>(b[6], b[7], b[8]);
    a[7] = _mm512_ternarylogic_epi64::<0xd2>(b[7], b[8], b[9]);
    a[8] = _mm512_ternarylogic_epi64::<0xd2>(b[8], b[9], b[5]);
    a[9] = _mm512_ternarylogic_epi64::<0xd2>(b[9], b[5], b[6]);
    a[10] = _mm512_ternarylogic_epi64::<0xd2>(b[10], b[11], b[12]);
    a[11] = _mm512_ternarylogic_epi64::<0xd2>(b[11], b[12], b[13]);
    a[12] = _mm512_ternarylogic_epi64::<0xd2>(b[12], b[13], b[14]);
    a[13] = _mm512_ternarylogic_epi64::<0xd2>(b[13], b[14], b[10]);
    a[14] = _mm512_ternarylogic_epi64::<0xd2>(b[14], b[10], b[11]);
    a[15] = _mm512_ternarylogic_epi64::<0xd2>(b[15], b[16], b[17]);
    a[16] = _mm512_ternarylogic_epi64::<0xd2>(b[16], b[17], b[18]);
    a[17] = _mm512_ternarylogic_epi64::<0xd2>(b[17], b[18], b[19]);
    a[18] = _mm512_ternarylogic_epi64::<0xd2>(b[18], b[19], b[15]);
    a[19] = _mm512_ternarylogic_epi64::<0xd2>(b[19], b[15], b[16]);
    a[20] = _mm512_ternarylogic_epi64::<0xd2>(b[20], b[21], b[22]);
    a[21] = _mm512_ternarylogic_epi64::<0xd2>(b[21], b[22], b[23]);
    a[22] = _mm512_ternarylogic_epi64::<0xd2>(b[22], b[23], b[24]);
    a[23] = _mm512_ternarylogic_epi64::<0xd2>(b[23], b[24], b[20]);
    a[24] = _mm512_ternarylogic_epi64::<0xd2>(b[24], b[20], b[21]);
    a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
    a
}
#[target_feature(enable = "avx512f")]
#[inline(never)]
unsafe fn permute_v3(words: &mut [[u64; 8]; 25]) {
    let mut a: [V; 25] = core::mem::transmute(*words);
    for &rc in &RC { a = v3(a, rc); }
    *words = core::mem::transmute::<[V; 25], [[u64; 8]; 25]>(a);
}
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn v1(mut a: [V; 25], rc: u64) -> [V; 25] {
    let c = [x3(a[0], a[5], x3(a[10], a[15], a[20])),x3(a[1], a[6], x3(a[11], a[16], a[21])),x3(a[2], a[7], x3(a[12], a[17], a[22])),x3(a[3], a[8], x3(a[13], a[18], a[23])),x3(a[4], a[9], x3(a[14], a[19], a[24]))];
    let e = [_mm512_rol_epi64::<1>(c[0]),_mm512_rol_epi64::<1>(c[1]),_mm512_rol_epi64::<1>(c[2]),_mm512_rol_epi64::<1>(c[3]),_mm512_rol_epi64::<1>(c[4])];
    let b = [_mm512_rol_epi64::<0>(x3(a[0], c[4], e[1])),_mm512_rol_epi64::<44>(x3(a[6], c[0], e[2])),_mm512_rol_epi64::<43>(x3(a[12], c[1], e[3])),_mm512_rol_epi64::<21>(x3(a[18], c[2], e[4])),_mm512_rol_epi64::<14>(x3(a[24], c[3], e[0])),_mm512_rol_epi64::<28>(x3(a[3], c[2], e[4])),_mm512_rol_epi64::<20>(x3(a[9], c[3], e[0])),_mm512_rol_epi64::<3>(x3(a[10], c[4], e[1])),_mm512_rol_epi64::<45>(x3(a[16], c[0], e[2])),_mm512_rol_epi64::<61>(x3(a[22], c[1], e[3])),_mm512_rol_epi64::<1>(x3(a[1], c[0], e[2])),_mm512_rol_epi64::<6>(x3(a[7], c[1], e[3])),_mm512_rol_epi64::<25>(x3(a[13], c[2], e[4])),_mm512_rol_epi64::<8>(x3(a[19], c[3], e[0])),_mm512_rol_epi64::<18>(x3(a[20], c[4], e[1])),_mm512_rol_epi64::<27>(x3(a[4], c[3], e[0])),_mm512_rol_epi64::<36>(x3(a[5], c[4], e[1])),_mm512_rol_epi64::<10>(x3(a[11], c[0], e[2])),_mm512_rol_epi64::<15>(x3(a[17], c[1], e[3])),_mm512_rol_epi64::<56>(x3(a[23], c[2], e[4])),_mm512_rol_epi64::<62>(x3(a[2], c[1], e[3])),_mm512_rol_epi64::<55>(x3(a[8], c[2], e[4])),_mm512_rol_epi64::<39>(x3(a[14], c[3], e[0])),_mm512_rol_epi64::<41>(x3(a[15], c[4], e[1])),_mm512_rol_epi64::<2>(x3(a[21], c[0], e[2]))];
    a[0] = _mm512_ternarylogic_epi64::<0xd2>(b[0], b[1], b[2]);
    a[1] = _mm512_ternarylogic_epi64::<0xd2>(b[1], b[2], b[3]);
    a[2] = _mm512_ternarylogic_epi64::<0xd2>(b[2], b[3], b[4]);
    a[3] = _mm512_ternarylogic_epi64::<0xd2>(b[3], b[4], b[0]);
    a[4] = _mm512_ternarylogic_epi64::<0xd2>(b[4], b[0], b[1]);
    a[5] = _mm512_ternarylogic_epi64::<0xd2>(b[5], b[6], b[7]);
    a[6] = _mm512_ternarylogic_epi64::<0xd2>(b[6], b[7], b[8]);
    a[7] = _mm512_ternarylogic_epi64::<0xd2>(b[7], b[8], b[9]);
    a[8] = _mm512_ternarylogic_epi64::<0xd2>(b[8], b[9], b[5]);
    a[9] = _mm512_ternarylogic_epi64::<0xd2>(b[9], b[5], b[6]);
    a[10] = _mm512_ternarylogic_epi64::<0xd2>(b[10], b[11], b[12]);
    a[11] = _mm512_ternarylogic_epi64::<0xd2>(b[11], b[12], b[13]);
    a[12] = _mm512_ternarylogic_epi64::<0xd2>(b[12], b[13], b[14]);
    a[13] = _mm512_ternarylogic_epi64::<0xd2>(b[13], b[14], b[10]);
    a[14] = _mm512_ternarylogic_epi64::<0xd2>(b[14], b[10], b[11]);
    a[15] = _mm512_ternarylogic_epi64::<0xd2>(b[15], b[16], b[17]);
    a[16] = _mm512_ternarylogic_epi64::<0xd2>(b[16], b[17], b[18]);
    a[17] = _mm512_ternarylogic_epi64::<0xd2>(b[17], b[18], b[19]);
    a[18] = _mm512_ternarylogic_epi64::<0xd2>(b[18], b[19], b[15]);
    a[19] = _mm512_ternarylogic_epi64::<0xd2>(b[19], b[15], b[16]);
    a[20] = _mm512_ternarylogic_epi64::<0xd2>(b[20], b[21], b[22]);
    a[21] = _mm512_ternarylogic_epi64::<0xd2>(b[21], b[22], b[23]);
    a[22] = _mm512_ternarylogic_epi64::<0xd2>(b[22], b[23], b[24]);
    a[23] = _mm512_ternarylogic_epi64::<0xd2>(b[23], b[24], b[20]);
    a[24] = _mm512_ternarylogic_epi64::<0xd2>(b[24], b[20], b[21]);
    a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
    a
}
#[target_feature(enable = "avx512f")]
#[inline(never)]
unsafe fn permute_v1(words: &mut [[u64; 8]; 25]) {
    let mut a: [V; 25] = core::mem::transmute(*words);
    for &rc in &RC { a = v1(a, rc); }
    *words = core::mem::transmute::<[V; 25], [[u64; 8]; 25]>(a);
}
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn v2(mut a: [V; 25], rc: u64) -> [V; 25] {
    let c = [x3(a[0], a[5], x3(a[10], a[15], a[20])),x3(a[1], a[6], x3(a[11], a[16], a[21])),x3(a[2], a[7], x3(a[12], a[17], a[22])),x3(a[3], a[8], x3(a[13], a[18], a[23])),x3(a[4], a[9], x3(a[14], a[19], a[24]))];
    let e = [_mm512_rol_epi64::<1>(c[0]),_mm512_rol_epi64::<1>(c[1]),_mm512_rol_epi64::<1>(c[2]),_mm512_rol_epi64::<1>(c[3]),_mm512_rol_epi64::<1>(c[4])];
    let b = [_mm512_rol_epi64::<0>(x3(a[0], c[4], e[1])),_mm512_rol_epi64::<44>(x3(a[6], c[0], e[2])),_mm512_rol_epi64::<43>(x3(a[12], c[1], e[3])),_mm512_rol_epi64::<21>(x3(a[18], c[2], e[4])),_mm512_rol_epi64::<14>(x3(a[24], c[3], e[0])),_mm512_rol_epi64::<28>(x3(a[3], c[2], e[4])),_mm512_rol_epi64::<20>(x3(a[9], c[3], e[0])),_mm512_rol_epi64::<3>(x3(a[10], c[4], e[1])),_mm512_rol_epi64::<45>(x3(a[16], c[0], e[2])),_mm512_rol_epi64::<61>(x3(a[22], c[1], e[3])),_mm512_rol_epi64::<1>(x3(a[1], c[0], e[2])),_mm512_rol_epi64::<6>(x3(a[7], c[1], e[3])),_mm512_rol_epi64::<25>(x3(a[13], c[2], e[4])),_mm512_rol_epi64::<8>(x3(a[19], c[3], e[0])),_mm512_rol_epi64::<18>(x3(a[20], c[4], e[1])),_mm512_rol_epi64::<27>(x3(a[4], c[3], e[0])),_mm512_rol_epi64::<36>(x3(a[5], c[4], e[1])),_mm512_rol_epi64::<10>(x3(a[11], c[0], e[2])),_mm512_rol_epi64::<15>(x3(a[17], c[1], e[3])),_mm512_rol_epi64::<56>(x3(a[23], c[2], e[4])),_mm512_rol_epi64::<62>(x3(a[2], c[1], e[3])),_mm512_rol_epi64::<55>(x3(a[8], c[2], e[4])),_mm512_rol_epi64::<39>(x3(a[14], c[3], e[0])),_mm512_rol_epi64::<41>(x3(a[15], c[4], e[1])),_mm512_rol_epi64::<2>(x3(a[21], c[0], e[2]))];
    a[0] = _mm512_xor_si512(b[0], _mm512_andnot_si512(b[1], b[2]));
    a[1] = _mm512_xor_si512(b[1], _mm512_andnot_si512(b[2], b[3]));
    a[2] = _mm512_xor_si512(b[2], _mm512_andnot_si512(b[3], b[4]));
    a[3] = _mm512_xor_si512(b[3], _mm512_andnot_si512(b[4], b[0]));
    a[4] = _mm512_xor_si512(b[4], _mm512_andnot_si512(b[0], b[1]));
    a[5] = _mm512_xor_si512(b[5], _mm512_andnot_si512(b[6], b[7]));
    a[6] = _mm512_xor_si512(b[6], _mm512_andnot_si512(b[7], b[8]));
    a[7] = _mm512_xor_si512(b[7], _mm512_andnot_si512(b[8], b[9]));
    a[8] = _mm512_xor_si512(b[8], _mm512_andnot_si512(b[9], b[5]));
    a[9] = _mm512_xor_si512(b[9], _mm512_andnot_si512(b[5], b[6]));
    a[10] = _mm512_xor_si512(b[10], _mm512_andnot_si512(b[11], b[12]));
    a[11] = _mm512_xor_si512(b[11], _mm512_andnot_si512(b[12], b[13]));
    a[12] = _mm512_xor_si512(b[12], _mm512_andnot_si512(b[13], b[14]));
    a[13] = _mm512_xor_si512(b[13], _mm512_andnot_si512(b[14], b[10]));
    a[14] = _mm512_xor_si512(b[14], _mm512_andnot_si512(b[10], b[11]));
    a[15] = _mm512_xor_si512(b[15], _mm512_andnot_si512(b[16], b[17]));
    a[16] = _mm512_xor_si512(b[16], _mm512_andnot_si512(b[17], b[18]));
    a[17] = _mm512_xor_si512(b[17], _mm512_andnot_si512(b[18], b[19]));
    a[18] = _mm512_xor_si512(b[18], _mm512_andnot_si512(b[19], b[15]));
    a[19] = _mm512_xor_si512(b[19], _mm512_andnot_si512(b[15], b[16]));
    a[20] = _mm512_xor_si512(b[20], _mm512_andnot_si512(b[21], b[22]));
    a[21] = _mm512_xor_si512(b[21], _mm512_andnot_si512(b[22], b[23]));
    a[22] = _mm512_xor_si512(b[22], _mm512_andnot_si512(b[23], b[24]));
    a[23] = _mm512_xor_si512(b[23], _mm512_andnot_si512(b[24], b[20]));
    a[24] = _mm512_xor_si512(b[24], _mm512_andnot_si512(b[20], b[21]));
    a[0] = _mm512_xor_si512(a[0], _mm512_set1_epi64(rc as i64));
    a
}
#[target_feature(enable = "avx512f")]
#[inline(never)]
unsafe fn permute_v2(words: &mut [[u64; 8]; 25]) {
    let mut a: [V; 25] = core::mem::transmute(*words);
    for &rc in &RC { a = v2(a, rc); }
    *words = core::mem::transmute::<[V; 25], [[u64; 8]; 25]>(a);
}

fn time(f: unsafe fn(&mut [[u64; 8]; 25]), n: usize) -> (f64, u64) {
    let mut s = [[0u64; 8]; 25];
    for i in 0..25 { for l in 0..8 { s[i][l] = (i * 8 + l) as u64 * 0x9e3779b97f4a7c15; } }
    let t = std::time::Instant::now();
    for _ in 0..n { unsafe { f(black_box(&mut s)) }; }
    (t.elapsed().as_nanos() as f64 / n as f64, s[3][5] ^ s[24][0])
}
fn main() {
    assert!(is_x86_feature_detected!("avx512f"));
    for _ in 0..3 {
        let (a, ca) = time(permute_v0, 3_000_000);
        let (b, cb) = time(permute_v1, 3_000_000);
        let (c, cc) = time(permute_v2, 3_000_000);
        let (d, cd) = time(permute_v3, 3_000_000); assert!(cd == ca);
        assert!(ca == cb && cb == cc, "variants disagree");
        println!("ns per 8-lane permutation: current {a:.1} | theta folded {b:.1} | folded + andnot chi {c:.1} | xor-only theta {d:.1}");
    }
}
