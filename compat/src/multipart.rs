//! Messages given in parts: joined into the ordered byte string consumed by the verified core
//! (for the internal functions), or fed to the verified crate's hash streams part by part,
//! where the parts lie (for signing and verifying).

use alloc::vec::Vec;

// Split the range in half so recursion depth is bounded by the bit width of
// usize, even for messages containing many empty parts. Keeping the range
// explicit also lets Aeneas translate the shared slice of shared slices.
fn append_range(parts: &[&[u8]], start: usize, end: usize, out: &mut Vec<u8>) {
    let count = end - start;
    if count == 1 {
        out.extend_from_slice(parts[start]);
    } else if count > 1 {
        let middle = start + count / 2;
        append_range(parts, start, middle, out);
        append_range(parts, middle, end, out);
    }
}

pub(crate) fn join(parts: &[&[u8]]) -> Vec<u8> {
    let mut message = Vec::new();
    append_range(parts, 0, parts.len(), &mut message);
    message
}

/// A hash of the verified crate fed a message piece by piece.
pub(crate) trait Absorb {
    /// Append `part` to the message.
    fn absorb(&mut self, part: &[u8]);
}

impl<const N: usize> Absorb for slhdsa::hash::PrfMsg<N> {
    fn absorb(&mut self, part: &[u8]) {
        slhdsa::hash::PrfMsg::absorb(self, part);
    }
}

impl<const N: usize> Absorb for slhdsa::hash::HMsg<N> {
    fn absorb(&mut self, part: &[u8]) {
        slhdsa::hash::HMsg::absorb(self, part);
    }
}

impl<const N: usize> Absorb for slhdsa::shake::hash::PrfMsg<N> {
    fn absorb(&mut self, part: &[u8]) {
        slhdsa::shake::hash::PrfMsg::absorb(self, part);
    }
}

impl<const N: usize> Absorb for slhdsa::shake::hash::HMsg<N> {
    fn absorb(&mut self, part: &[u8]) {
        slhdsa::shake::hash::HMsg::absorb(self, part);
    }
}

/// Feed `M' = toByte(0, 1) ‖ toByte(|ctx|, 1) ‖ ctx ‖ parts[0] ‖ parts[1] ‖ …` to `s`, each part
/// where it lies (`ctx` at most 255 bytes).
pub(crate) fn absorb_message<S: Absorb>(s: &mut S, ctx: &[u8], parts: &[&[u8]]) {
    s.absorb(&[0, ctx.len() as u8]);
    s.absorb(ctx);
    let mut i = 0;
    while i < parts.len() {
        s.absorb(parts[i]);
        i += 1;
    }
}
