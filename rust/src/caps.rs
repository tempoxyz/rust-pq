//! Unified runtime CPU capability bitmask and opt-in differential-fuzzing
//! isolation (`fuzz-dispatch`).
//!
//! All runtime probes collapse into a single [`BackendCaps`] bitmask. When the
//! `fuzz-dispatch` feature is enabled, callers (such as differential fuzzers)
//! may apply a thread-local (with `std`) or process-wide (in `no_std`) mask
//! via [`with_caps_mask`] or [`set_caps_mask`]:
//!
//! ```text
//! effective = detected & mask
//! ```
//!
//! The mask can only **clear** capability bits and can never set a feature the
//! host CPU lacks, preserving both runtime safety (no `SIGILL`) and the
//! one-way soundness invariant (`effective.contains(f) ==> detected.contains(f)`).

#[cfg(feature = "fuzz-dispatch")]
use core::sync::atomic::{AtomicU32, Ordering};

/// Runtime-detected and maskable hardware backend capabilities.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BackendCaps(u32);

impl BackendCaps {
    /// Pure portable Rust fallback (no hardware/SIMD acceleration).
    pub const PORTABLE: Self = Self(0);

    /// x86-64 BMI2 scalar bit-manipulation specialization (`scalar_bmi2`).
    pub const X86_BMI2: Self = Self(1 << 0);
    /// x86-64 SHA-NI + SSSE3 + SSE4.1 SHA-256 acceleration.
    pub const X86_SHA_NI: Self = Self(1 << 1);
    /// x86-64 AVX2 8-lane SHA-256 chains and SHA-512 compression.
    pub const X86_AVX2: Self = Self(1 << 2);
    /// x86-64 AVX-512F + AVX-512BW wide SHA-256/SHA-512/Keccak kernels.
    pub const X86_AVX512: Self = Self(1 << 3);
    /// x86-64 AVX-512VL 256-bit EVEX prescheduled SHA-256 streaming.
    pub const X86_AVX512_VL: Self = Self(1 << 4);
    /// x86-64 scalar streaming SHA-2 path (disabling falls back to portable).
    pub const X86_SCALAR_STREAM: Self = Self(1 << 5);

    /// AArch64 NEON SIMD kernels (Keccak batching, prerequisite for SHA-2/SHA-3).
    pub const ARM_NEON: Self = Self(1 << 8);
    /// AArch64 ARMv8 SHA-256 instructions (`neon + sha2`).
    pub const ARM_SHA2: Self = Self(1 << 9);
    /// AArch64 ARMv8.2 SHA-512 / SHA-3 instructions (`neon + sha3`).
    pub const ARM_SHA3: Self = Self(1 << 10);
    /// AArch64 `sha2-platform` multi-block SHA-256/SHA-512 backend.
    pub const ARM_PLATFORM_SHA2: Self = Self(1 << 11);
    /// AArch64 scalar-oriented Keccak-f[1600] kernel (non-Apple targets).
    pub const ARM_ORIENTED_KECCAK: Self = Self(1 << 12);

    /// All capability bits enabled (identity mask).
    pub const ALL: Self = Self(u32::MAX);

    /// Construct a capability mask from raw bits.
    #[inline]
    #[must_use]
    pub const fn from_bits(bits: u32) -> Self {
        Self(bits)
    }

    /// Return the underlying raw bit representation.
    #[inline]
    #[must_use]
    pub const fn bits(self) -> u32 {
        self.0
    }

    /// Bitwise union of two capability sets.
    #[inline]
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    /// Bitwise intersection of two capability sets.
    #[inline]
    #[must_use]
    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    /// Return `true` iff every bit in `required` is set in `self`.
    #[inline]
    #[must_use]
    pub const fn contains(self, required: Self) -> bool {
        (self.0 & required.0) == required.0
    }

    /// Return `true` when no accelerated backend bits are enabled.
    #[inline]
    #[must_use]
    pub const fn is_portable(self) -> bool {
        self.0 == 0
    }

    /// Detect the unmasked hardware capabilities of the running CPU and build.
    #[inline]
    #[must_use]
    pub fn detect() -> Self {
        #[allow(unused_mut)]
        let mut bits = 0u32;

        #[cfg(all(feature = "simd", target_arch = "x86_64", target_feature = "sse2"))]
        {
            bits |= Self::X86_SCALAR_STREAM.0;
            if crate::sha256::stream::raw_has_bmi2() {
                bits |= Self::X86_BMI2.0;
            }
            if crate::sha256::x86::raw_has_sha_ni() {
                bits |= Self::X86_SHA_NI.0;
            }
            if crate::sha256::x86::raw_has_avx2() {
                bits |= Self::X86_AVX2.0;
            }
            if crate::sha256::x86::raw_has_avx512() {
                bits |= Self::X86_AVX512.0;
            }
            if crate::sha256::stream::raw_has_avx512vl() {
                bits |= Self::X86_AVX512_VL.0;
            }
        }

        #[cfg(all(target_arch = "aarch64", target_endian = "little"))]
        {
            if cfg!(target_feature = "neon") {
                bits |= Self::ARM_NEON.0;
            }
            #[cfg(feature = "hw-sha2")]
            {
                let has_sha2 = {
                    #[cfg(any(target_os = "none", all(target_feature = "neon", target_feature = "sha2")))]
                    {
                        cfg!(all(target_feature = "neon", target_feature = "sha2"))
                    }
                    #[cfg(not(any(target_os = "none", all(target_feature = "neon", target_feature = "sha2"))))]
                    {
                        std::arch::is_aarch64_feature_detected!("neon")
                            && std::arch::is_aarch64_feature_detected!("sha2")
                    }
                };
                if has_sha2 {
                    bits |= Self::ARM_NEON.0 | Self::ARM_SHA2.0;
                }
                let has_sha3 = {
                    #[cfg(any(target_os = "none", all(target_feature = "neon", target_feature = "sha3")))]
                    {
                        cfg!(all(target_feature = "neon", target_feature = "sha3"))
                    }
                    #[cfg(not(any(target_os = "none", all(target_feature = "neon", target_feature = "sha3"))))]
                    {
                        std::arch::is_aarch64_feature_detected!("neon")
                            && std::arch::is_aarch64_feature_detected!("sha3")
                    }
                };
                if has_sha3 {
                    bits |= Self::ARM_NEON.0 | Self::ARM_SHA3.0;
                }
            }
            #[cfg(feature = "simd")]
            {
                bits |= Self::ARM_PLATFORM_SHA2.0;
                #[cfg(not(target_vendor = "apple"))]
                {
                    bits |= Self::ARM_ORIENTED_KECCAK.0;
                }
            }
        }

        Self(bits)
    }

    /// Effective runtime capabilities after applying any active `fuzz-dispatch` mask.
    ///
    /// Always satisfies `Self::effective().bits() & !Self::detect().bits() == 0`.
    #[inline]
    #[must_use]
    pub fn effective() -> Self {
        #[cfg(feature = "fuzz-dispatch")]
        {
            Self::detect().intersection(caps_mask())
        }
        #[cfg(not(feature = "fuzz-dispatch"))]
        {
            Self::detect()
        }
    }
}

/// Named backend isolation profile for differential fuzzing harnesses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsolationProfile {
    /// Human-readable backend tier label (e.g. `"portable"`, `"x86-avx512"`).
    pub name: &'static str,
    /// Capability mask applied via `effective = detected & mask`.
    pub mask: BackendCaps,
}

/// Standard isolation profiles covering every x86-64 and AArch64 backend tier.
pub const ISOLATION_PROFILES: &[IsolationProfile] = &[
    IsolationProfile { name: "portable", mask: BackendCaps::PORTABLE },
    IsolationProfile { name: "x86-scalar-stream", mask: BackendCaps::X86_SCALAR_STREAM },
    IsolationProfile { name: "x86-bmi2", mask: BackendCaps::X86_SCALAR_STREAM.union(BackendCaps::X86_BMI2) },
    IsolationProfile { name: "x86-sha-ni", mask: BackendCaps::X86_SCALAR_STREAM.union(BackendCaps::X86_SHA_NI) },
    IsolationProfile { name: "x86-avx2", mask: BackendCaps::X86_SCALAR_STREAM.union(BackendCaps::X86_AVX2) },
    IsolationProfile { name: "x86-avx512", mask: BackendCaps::X86_SCALAR_STREAM.union(BackendCaps::X86_AVX512) },
    IsolationProfile {
        name: "x86-avx512-stream",
        mask: BackendCaps::X86_SCALAR_STREAM
            .union(BackendCaps::X86_BMI2)
            .union(BackendCaps::X86_AVX2)
            .union(BackendCaps::X86_AVX512)
            .union(BackendCaps::X86_AVX512_VL),
    },
    IsolationProfile { name: "arm-oriented-keccak", mask: BackendCaps::ARM_ORIENTED_KECCAK },
    IsolationProfile { name: "arm-platform-sha2", mask: BackendCaps::ARM_PLATFORM_SHA2 },
    IsolationProfile { name: "arm-neon", mask: BackendCaps::ARM_NEON },
    IsolationProfile { name: "arm-neon-sha2", mask: BackendCaps::ARM_NEON.union(BackendCaps::ARM_SHA2) },
    IsolationProfile {
        name: "arm-neon-sha2-sha3",
        mask: BackendCaps::ARM_NEON
            .union(BackendCaps::ARM_SHA2)
            .union(BackendCaps::ARM_SHA3),
    },
    IsolationProfile { name: "all", mask: BackendCaps::ALL },
];

#[cfg(all(feature = "fuzz-dispatch", feature = "std", not(target_os = "none")))]
std::thread_local! {
    static THREAD_MASK: core::cell::Cell<u32> = const { core::cell::Cell::new(u32::MAX) };
}

#[cfg(feature = "fuzz-dispatch")]
static GLOBAL_MASK: AtomicU32 = AtomicU32::new(u32::MAX);

/// Read the active capability mask (thread-local when `std` is enabled,
/// process-global otherwise).
#[cfg(feature = "fuzz-dispatch")]
#[inline]
#[must_use]
pub fn caps_mask() -> BackendCaps {
    #[cfg(all(feature = "std", not(target_os = "none")))]
    {
        BackendCaps(THREAD_MASK.with(core::cell::Cell::get) & GLOBAL_MASK.load(Ordering::Relaxed))
    }
    #[cfg(not(all(feature = "std", not(target_os = "none"))))]
    {
        BackendCaps(GLOBAL_MASK.load(Ordering::Relaxed))
    }
}

/// Set the active capability mask and return the previous mask.
///
/// With `std`, updates the current thread mask (safe for parallel fuzzing);
/// in `no_std`, updates the process-wide atomic mask.
#[cfg(feature = "fuzz-dispatch")]
#[inline]
#[must_use]
pub fn set_caps_mask(mask: BackendCaps) -> BackendCaps {
    #[cfg(all(feature = "std", not(target_os = "none")))]
    {
        BackendCaps(THREAD_MASK.with(|cell| cell.replace(mask.0)))
    }
    #[cfg(not(all(feature = "std", not(target_os = "none"))))]
    {
        BackendCaps(GLOBAL_MASK.swap(mask.0, Ordering::Relaxed))
    }
}

/// Set the process-wide global mask (intersected with thread-local masks when `std` is active).
#[cfg(feature = "fuzz-dispatch")]
#[inline]
#[must_use]
pub fn set_global_caps_mask(mask: BackendCaps) -> BackendCaps {
    BackendCaps(GLOBAL_MASK.swap(mask.0, Ordering::Relaxed))
}

/// RAII guard restoring the previous capability mask on drop (even on unwind).
#[cfg(feature = "fuzz-dispatch")]
pub struct CapsGuard {
    prev: BackendCaps,
}

#[cfg(feature = "fuzz-dispatch")]
impl Drop for CapsGuard {
    #[inline]
    fn drop(&mut self) {
        let _ = set_caps_mask(self.prev);
    }
}

/// Run `f` with the active capability mask temporarily set to `mask`.
#[cfg(feature = "fuzz-dispatch")]
#[inline]
pub fn with_caps_mask<R>(mask: BackendCaps, f: impl FnOnce() -> R) -> R {
    let _guard = CapsGuard {
        prev: set_caps_mask(mask),
    };
    f()
}

/// Detect the unmasked host CPU capabilities.
#[cfg(feature = "fuzz-dispatch")]
#[inline]
#[must_use]
pub fn detected_caps() -> BackendCaps {
    BackendCaps::detect()
}

/// Effective runtime capabilities (`detected & mask`).
#[cfg(feature = "fuzz-dispatch")]
#[inline]
#[must_use]
pub fn effective_caps() -> BackendCaps {
    BackendCaps::effective()
}

/// Internal zero-cost gate checked by runtime dispatch sites.
///
/// Constant-folds to `true` when `fuzz-dispatch` is disabled.
#[inline]
#[must_use]
#[allow(dead_code)]
pub(crate) fn allow(required: BackendCaps) -> bool {
    #[cfg(feature = "fuzz-dispatch")]
    {
        caps_mask().contains(required)
    }
    #[cfg(not(feature = "fuzz-dispatch"))]
    {
        let _ = required;
        true
    }
}
