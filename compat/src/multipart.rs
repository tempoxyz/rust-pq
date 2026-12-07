//! Multi-part message assembly.

use alloc::vec::Vec;

/// Concatenate all message slices in order.
pub(crate) fn join(parts: &[&[u8]]) -> Vec<u8> {
    slhdsa::adapter::join(parts)
}
