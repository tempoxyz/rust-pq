import re,sys
p='src/shake256.rs'; s=open(p).read()
s=s.replace('fn permute(state: &mut [u64; 25]) {','pub static CNT_S: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);\npub static CNT_W: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);\nfn permute(state: &mut [u64; 25]) {\n    CNT_S.fetch_add(1, core::sync::atomic::Ordering::Relaxed);',1)
open(p,'w').write(s)
p='src/shake256/parallel.rs'; s=open(p).read()
old='''        pub(super) unsafe fn permute(words: &mut States) {
            // Register conversions'''
assert old in s
s=s.replace(old,'''        pub(super) unsafe fn permute(words: &mut States) {
            crate::shake256::CNT_W.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
            // Register conversions''')
open(p,'w').write(s)
p='examples/prof.rs'; s=open(p).read()
s=s.replace('        let t = std::time::Instant::now();','        let w0 = slhdsa::shake256::CNT_W.load(std::sync::atomic::Ordering::Relaxed); let s0 = slhdsa::shake256::CNT_S.load(std::sync::atomic::Ordering::Relaxed);\n        let t = std::time::Instant::now();')
s=s.replace('        println!(','        let w = (slhdsa::shake256::CNT_W.load(std::sync::atomic::Ordering::Relaxed) - w0) as f64 / $n as f64; let sc = (slhdsa::shake256::CNT_S.load(std::sync::atomic::Ordering::Relaxed) - s0) as f64 / $n as f64;\n        println!("COUNT {} {} wide {:.1} scalar {:.1}", stringify!($set), $op, w, sc);\n        println!(')
open(p,'w').write(s)
