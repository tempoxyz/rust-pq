#![no_std]

/// Panic handler matching `elf-harness/src/main.rs` (`exit(101)`), used as the target of
/// unreachable panic branches in `rpq_compress_portable` and `schedule` (LTO internalizes
/// `main.rs`'s copy).
#[unsafe(no_mangle)]
pub extern "C" fn rpq_panic_abort() -> ! {
    unsafe {
        core::arch::asm!(
            "mov w0, #101",
            "mov w8, #94",
            "svc #0",
            "brk #1",
            options(noreturn, nostack),
        );
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn rpq_compress_portable(state: &[u32; 8], data: &[u8], off: usize) -> [u32; 8] {
    sha256_lib::sha256::compress_portable(state, data, off)
}
