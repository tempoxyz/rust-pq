# Local fault-attack surface of the rust-pq SLH-DSA implementation

Scope and conventions. Everything under "Cited Findings" was read from files in `/Users/alpharush/dev/rust-pq` on branch `apple/remodel-current-codegen` (working tree, 2026-12-04). Citations are `path:line` relative to the repository root. Everything under "Inferences" is my own reasoning or arithmetic and is labelled as such. No web sources were used. "OTS misuse" means: a WOTS+ key signs a value other than the one value it is supposed to sign. "Valid-wrong" means the resulting SLH-DSA signature still verifies; "invalid-wrong" means a one-time key signed a wrong value but the whole signature does not verify.

Notation: n, h, d, h' (`hp`), a, k from `rust/src/params.rs:41-46`; `len = 2n + 3` (`rust/src/params.rs:55-57`).

---

## 1. Signing paths: where each layer's root is computed and what the next layer signs

### Takeaway
There are four structurally different drivers. The serial uncached signer and the cached signer (on a layer-d-2 miss) take the next WOTS+ message from `xmss_pk_from_sig` applied to the layer's own just-produced signature. The uncached parallel signer instead climbs from an independently computed leaf public key plus the authentication nodes. The cached signer on a layer-d-2 hit takes the message straight from the last element of a heap `Vec` (`tree_root(d2_tree)`) with no check. No path compares any root against a second computation, and no path verifies the finished signature.

### Cited Findings

**Entry points and dispatch**
- Uncached entry points: `slh_sign_internal` (`rust/src/slh.rs:95-103`), `slh_sign` (`rust/src/slh.rs:131-149`), both expanding the `sign_digest!` macro (`rust/src/slh.rs:59-79`). SHAKE with `platform-sha2` routes non-empty messages through `shake_sign_ctx` (`rust/src/slh.rs:141-146`, `175-189`), SHA-2 with `platform-sha2` routes messages of 1024 bytes or more through `message::sign` (`rust/src/slh.rs:135-140`, `rust/src/slh/message.rs:130-131`). Per-set wrappers are generated in `rust/src/sets.rs:51-66`, `97-104`.
- The SHAKE family reuses the same `xmss.rs`, `ht.rs`, `slh.rs`, `api.rs`, `adapter.rs` sources via `#[path]` (`rust/src/shake/mod.rs:19-28`) with its own `wots`, `fors`, `batch`, `fors_batch`, `hash` (`rust/src/shake/mod.rs:9-18`).
- With feature `parallel` on a hosted target, `sign_digest!` first tries `parallel::sign` and returns its result if `Some` (`rust/src/slh.rs:66-69`); it returns `None` when fewer than two threads are available or `hp == 0` (`rust/src/slh/parallel.rs:230-233`).
- Cached entry points: `TopTreeCache::sign_internal` (`rust/src/cache.rs:2020-2061`), `sign_internal_mut` (`2066-2115`), `sign` (`2120-2166`), `sign_deterministic` (`2170-2182`), `sign_mut` (`2187-2241`), `sign_deterministic_mut` (`2245-2257`); free functions `sign_cached`, `sign_deterministic_cached`, `sign_cached_mut`, `sign_deterministic_cached_mut` (`2304-2345`); typed per-set wrappers for all twelve sets (`2353-2459`). All of them end in `sha2_ops::sign_from_digest` (`278-359`) or `shake_ops::sign_from_digest` (`1463-1541`).
- The `cache` module only exists with feature `platform-sha2` (`rust/src/lib.rs:89-90`); `parallel` implies `platform-sha2` (`rust/Cargo.toml` `[features]`: `parallel = ["platform-sha2", "dep:zeroize"]`).

**Serial uncached path**
- FORS: `sig_fors = fors_sign(...)`, then `pk_fors = fors_pk_from_sig(sig_fors, ...)`, then `ht_sign(pk_fors, ...)` (`rust/src/slh.rs:70-72`). The FORS public key signed by layer 0 is therefore recomputed from the emitted FORS signature bytes.
- Hypertree: `ht_sign` loops `j = 0..d`; each iteration calls `xmss_sign(&root, ...)` and then `root = next_message(...)` (`rust/src/ht.rs:23-31`). `next_message` returns `xmss_pk_from_sig(p, leaf, sig, message, seed, adrs)` for `j + 1 < d` and skips the top layer (`rust/src/ht.rs:36-44`).
- `xmss_sign` is `wots_sign` followed by `hp` calls to `xmss_node(sk_seed, (idx >> j) ^ 1, j, ...)`, each appended to the signature `Vec` (`rust/src/xmss.rs:71-79`). `xmss_pk_from_sig` is `wots_pk_from_sig` then `climb` over the authentication path read back out of the signature bytes (`rust/src/xmss.rs:113-123`, `85-110`).
- `xmss_node` is `#[inline(never)]` and dispatches: SHA-2 x86 AVX-512 `wide::batch_root` for heights 2..4, SHA-2 AArch64 `arm::batch_root` for heights 1..4, SHAKE `batch::xmss_subtree` for height >= 1, else the recursive FIPS form (`rust/src/xmss.rs:16-48`). For SHAKE with `hp >= 3`, `xmss_sign` is replaced wholesale by `batch::xmss_sign_batch` (`rust/src/xmss.rs:59-70`, `rust/src/shake/batch.rs:748-765`).
- The top layer's root is never computed and `PK.root` is not consulted by `ht_sign` (it takes no `pk_root` argument, `rust/src/ht.rs:10-17`). `pk_root` is read only for `h_msg` (`rust/src/slh.rs:99-101`).

**Platform SIMD kernels used inside those paths (buffers)**
- AArch64 SHA-2 `batch_root_16` / `batch_root_512`: leaves into a stack array `roots = [[0u8; N]; 16]`, then in-place level reduction (`rust/src/xmss/arm.rs:37-74`, `76-123`).
- x86 AVX-512 SHA-2 `batch_root`: same shape, `roots = [[0u8; N]; 16]`, reduced in place with `hash2` (`rust/src/xmss/wide.rs:3-32`).
- FORS: batches of up to 128 leaves in stack arrays `blocks`/`vals`, reduced in place (`rust/src/fors.rs:17-18`, `30-98`); x86 `wide::subtree` uses `nodes = [[0u8; N]; BATCH]` (`rust/src/fors/wide.rs:4-33`); AArch64 `arm::subtree` and `arm::pk_from_sig` (`rust/src/fors/arm.rs:7`, `73`).
- WOTS+: `wots_pk_gen`, `wots_sign`, `wots_pk_from_sig` dispatch to `arm::pk_gen` / `arm::sign` / `arm::recover` on AArch64 and `wide::recover` on AVX-512 (`rust/src/wots.rs:55-107`, `rust/src/wots/wide.rs:3-16`).

**Uncached parallel path (`rust/src/slh/parallel.rs`)**
- Phase 1 jobs: every XMSS authentication node of all `d` layers, split into subtrees (`250-282`), plus the signing-leaf WOTS+ public key of layers `0..d-1` (`284-292`), plus FORS secrets and authentication nodes (`294-485`). Results are published into heap vectors of `OnceLock<[u8; N]>`: `xmss_slots`, `leaf_pks`, `fors_direct`, `fors_split` (`490-495`).
- Whichever thread finishes the last phase-1 job reduces split subtrees (`reduce_tree`, `19-42`), assembles `sig_fors`, assembles `xmss_auth`, and computes `roots`: `roots[0] = fors_pk_from_sig(sig_fors)` and, for `j < d-1`, `roots[j+1]` by climbing from `leaf_pks[j]` with the siblings in `xmss_auth` (`699-763`). The three vectors are stored in `OnceLock` cells (`765-767`).
- Phase 2: threads call `wots_sign(&roots[j], ...)` for each layer in parallel (`802-816`). The signature is assembled from `sig_fors`, `wots_sigs[j]` and `xmss_auth` (`822-835`).
- So in this path the message for layer `j+1` is NOT derived from layer `j`'s WOTS+ signature; it is derived from a separately computed leaf public key (`xmss_node(sk, index, 0, ...)`, `553-559`) and the authentication nodes.
- Parallel key generation: `keygen` computes `2^(hp - sub_h)` subtree roots into `OnceLock` slots and reduces them with `reduce_tree` (`45-93`); it is used by `slh_keygen_internal` (`rust/src/slh.rs:32-34`).
- Worker pool: a global persistent pool (`rust/src/pool.rs:255`, `266`); `execute(max_threads, scrub, f)` (`319`); with `scrub` each worker zeroizes a 64 KiB stack scratch after the job (`178-186`, `234-235`).

**Cached path (`rust/src/cache.rs`)**
- Structure: `TopTreeCache { family, hp, d, pk_seed, top_tree: Vec<[u8; N]>, layer_d2: Vec<LayerD2Entry<N>>, layer_d2_capacity }` (`63-77`); `LayerD2Entry { tree_index: u64, nodes: Vec<[u8; N]> }` (`39-43`). Trees are stored level-contiguous, root last (`69-71`, `79-90`, `103-107`).
- Serial cached signing, SHA-2 (`278-359`) and SHAKE (`1463-1541`), identical in shape:
  - FORS as in the uncached path: `root = fors_pk_from_sig(sig_fors)` (`312-313`, `1496-1497`).
  - Layers `j < d-2`, and layer `d-2` on a miss: `s = xmss_sign(&root)`, `root = xmss_pk_from_sig(s, &root)` (`345-353`, `1527-1535`).
  - Layer `d-2` on a hit: `wots_sign(&root)`, `append_auth_path(d2_tree, ...)`, `root = tree_root(d2_tree)` (`334-344`, `1517-1526`). The source comment says "Skip both auth path AND xmss_pk_from_sig" (`335`).
  - Top layer `d-1`: `wots_sign(&root)` and `append_auth_path(top_tree, ...)` (`323-332`, `1507-1515`).
- Parallel cached signing (`sign_parallel`, SHA-2 `363-507`, SHAKE `1545-1791`): pool jobs for the uncached layers' authentication nodes and FORS (`408-465`); then a serial tail that computes `root = fors_pk_from_sig(sig[fors_start..])` (`473`, `1757`), and per layer `wots_sign(&root)` followed by either `append_auth_path(top_tree)` (`483-484`), or on a d-2 hit `append_auth_path(d2_tree); root = tree_root(d2_tree)` (`486-489`, `1770-1773`), or `root = xmss_pk_from_sig(p, index, &sig[start..], &root, ...)` on the bytes already in the signature buffer (`491-503`, `1775-1787`).
- Early returns at the top of the cached functions on this branch: the `ctx.len() > 255` check (`2128-2130`, `2195-2197`), `assert_compatible` (`2027`, `2073`, `2131`, `2198`), the `sign_parallel` early return at the top of `sign_from_digest` (`296-310`, `1480-1494`), and the O(1) direct-index lookup in `lookup_cached_index` (`2462-2473`). I saw no other fast path.
- MRU `*_mut` path: `lookup_or_populate_d2` returns a hit (moving it to the front) or, on a miss with capacity > 0, calls `build_xmss_tree(p.hp, p.d - 2, tree_d2, sk_seed, pk_seed)`, evicts the last entry if full, inserts at the front (`1965-2005`). The freshly built tree is then used as a "hit" in the same call (`2086-2094`, `2211-2219`), so its root is signed by the top layer without ever passing through `xmss_pk_from_sig`.
- `build_xmss_tree`: allocates `vec![[0u8; N]; total]`, fills `2^hp` leaves with `wots_pk_gen` (optionally via `build_leaves_parallel` on the pool), then hashes levels `1..=hp` (`187-227`, SHAKE `1376-1419`). `build_leaves_parallel` passes chunks through `OnceLock<Vec<[u8; N]>>` and copies them into the tree (`230-276`).
- `TopTreeCache::new` builds the top tree and asserts `tree_root(&top_tree) == pk_root` from `sk` (`1804-1828`). `keygen_with_cache` builds the top tree and writes `tree_root(&top_tree)` into `sk` and `pk` as `PK.root` with no comparison (`2267-2301`). `precompute_layer_d2` builds all `2^hp` layer-d-2 trees with no check on any of them (`1864-1891`).

### Inferences
- Summary table (my reading of the code above):

| Path | Root fed to layer j+1 comes from | Buffer holding it before use |
|---|---|---|
| Serial uncached, layers 0..d-2 | `xmss_pk_from_sig` on the layer's own signature bytes (`ht.rs:40`) | stack `[u8; N]` (`ht.rs:19,26`) |
| Serial uncached, FORS | `fors_pk_from_sig` on `sig_fors` (`slh.rs:71`) | stack |
| Parallel uncached | climb from `leaf_pks[j]` + `xmss_auth` (`slh/parallel.rs:746-763`) | heap `Vec` inside `OnceLock` (`roots_cell`, `765-767`), read by other threads (`802-810`) |
| Cached, miss / lower layers | `xmss_pk_from_sig` (`cache.rs:347,352,495,502`) | stack |
| Cached, layer d-2 hit (precomputed or MRU, including the MRU entry built in the same call) | `tree_root(d2_tree)` = last element of the entry's `Vec` (`cache.rs:344,488,1526,1772`) | long-lived heap `Vec` |
| Cached, top layer | not computed; authentication path copied from `top_tree` (`cache.rs:332,484`) | long-lived heap `Vec` |

- The uncached parallel signer and the cached parallel signer compute the same value (layer root) by two different routes already present in the repository: leaf public key + climb (`slh/parallel.rs:746-763`) versus `xmss_pk_from_sig` on the emitted bytes (`cache.rs:495,502`).

### Gaps
- I did not read `rust/src/shake/batch.rs:791-877` (the 8-lane body of `xmss_sign_batch`), `rust/src/shake/fors_batch.rs`, `rust/src/sha256/arm_wide.rs`, `rust/src/sha256/x86.rs`, `rust/src/sha512/*`, `rust/src/shake256/*` line by line; I only confirmed their entry points and that they are reached through the dispatchers cited above.
- `rust/src/api.rs`, `adapter.rs`, `batch_api.rs`, `prehash.rs` and the `compat/` crate were not read; I assume they reach the same `slh` / `cache` functions.
- The task brief mentions "fast paths near the top" of the cached signing functions; on this branch I found only the items listed above. If a pending PR adds others, they are not in this working tree.

---

## 2. Fault-sensitive values per path

### Takeaway
In every path, any single corrupted value that feeds a layer-j root (j < d-1) or the FORS public key makes the next WOTS+ key sign a wrong value. Whether the resulting signature still verifies depends on the path: in the serial paths nearly every such fault is valid-wrong (because the root is recomputed from the emitted bytes), while in the uncached parallel path and on a cached d-2 hit some faults give an invalid signature that nevertheless contains a WOTS+ signature on a wrong value. The top tree is the only part where a fault gives nothing but an invalid signature.

### Cited Findings
- Serial paths recompute the next message from the emitted signature (`rust/src/ht.rs:26,40`; `rust/src/cache.rs:346-347`, `351-352`). The verifier performs the same recomputation: `ht_verify` calls `xmss_pk_from_sig` per layer and compares only the final node to `PK.root` (`rust/src/ht.rs:61-69`).
- The uncached parallel path computes roots from `leaf_pks[j]` (output of `xmss_node(sk, index, 0, ...)`, i.e. `wots_pk_gen`) and `xmss_auth`, and computes the WOTS+ signatures afterwards from `roots` (`rust/src/slh/parallel.rs:553-559`, `744-763`, `802-816`). The emitted layer signature is `wots_sigs[j]` followed by `xmss_auth` (`829-834`).
- On a cached d-2 hit the emitted layer-d-2 signature is `wots_sign(&root)` plus siblings copied from `d2_tree`, and the top layer signs `d2_tree[len-1]` (`rust/src/cache.rs:336-344`, `95-107`).
- The top layer's authentication path is copied from `top_tree` and nothing above signs the top root (`rust/src/cache.rs:323-332`).
- FORS: the FORS address is `Adrs::new().with_tree(idx_tree).with_type(FORS_TREE).with_keypair(idx_leaf)` with `idx_tree`, `idx_leaf` taken from the message digest (`rust/src/slh.rs:61-65`); `fors_sign` emits `fors_sk_gen` values and `fors_node` siblings selected by `md` (`rust/src/fors.rs:112-131`); `fors_pk_from_sig` hashes the k recomputed roots (`rust/src/fors.rs:140-218`); layer 0 signs that value (`rust/src/slh.rs:71-72`).
- `R = prf_msg(sk_prf, addrnd, m)` and `digest = h_msg(R, pk_seed, pk_root, m)` (`rust/src/slh.rs:100-101`); the deterministic variant passes `PK.seed` as `addrnd` (`rust/src/slh.rs:92-93`, `rust/src/cache.rs:2180-2181`).
- The repository's removed checked signer documented the same mechanism: "A fault while one tree is being computed gives a wrong root, which the next layer would then sign correctly: the signature still verifies, and it shows a one-time key signing a second value, which is what a forger needs. Checking the finished signature cannot see that." (`git show 01580f6:rust/src/ht.rs`, lines 37-40.)

### Inferences
All classifications below are my analysis of the cited code. X denotes the faulted value; "under X" means leaves in the subtree rooted at X.

**A. Serial uncached signer, and cached signer on layers 0..d-3 and on a d-2 miss**

| Faulted value | Effect | Signature |
|---|---|---|
| Authentication-path node as emitted, or any leaf / internal node inside the `xmss_node` computation that produces it (`xmss.rs:75`, kernel arrays in `xmss/arm.rs`, `xmss/wide.rs`, `shake/batch.rs`) | Signer and verifier both climb with the faulted sibling, so both obtain the same wrong root R'; layer j+1 signs R' | valid-wrong |
| WOTS+ signature element of layer j (chain value from `wots_sign`, `wots.rs:68-84`) | `xmss_pk_from_sig` on the faulted bytes gives a wrong leaf and wrong root R'; verifier gets the same R' | valid-wrong |
| Anything inside the signer's `xmss_pk_from_sig` recomputation (`ht.rs:40`), or the stack variable `root` between `ht.rs:26` and the next `xmss_sign` | Layer j+1 signs R' but the emitted bytes of layer j imply the true R | invalid-wrong |
| FORS secret value, FORS sibling, or any node inside `fors_node` / `fors_batch` (`fors.rs:30-109`) | `fors_pk_from_sig` on the emitted bytes gives PK_FORS'; layer 0 signs it | valid-wrong |
| Fault inside the signer's `fors_pk_from_sig` (`slh.rs:71`) | Layer 0 signs a value that the emitted FORS signature does not hash to | invalid-wrong |
| Loop state `tree` / `leaf` (`ht.rs:20-21,28-29`), `adrs` | A WOTS+ key at a different (tree, leaf) signs this root, or the tree is computed at a wrong address | invalid-wrong for a different one-time key, or valid-wrong, depending on where it lands |
| `sk_seed` or `pk_seed` copy, transiently during one layer | Equivalent to faulting every node computed in that window | valid-wrong |
| Top layer (j = d-1): any authentication node or WOTS+ value | Verifier's final node differs from `PK.root`; nothing signs the top root | invalid, no OTS misuse |

**B. Uncached parallel signer**

| Faulted value | Effect | Signature |
|---|---|---|
| `xmss_slots[..]` value, a `reduce_tree` intermediate, or an `xmss_auth` element of layer j < d-1 (`slh/parallel.rs:550-551`, `719-742`) | Same value is used for the signer's climb and emitted | valid-wrong |
| `leaf_pks[j]` or the `wots_pk_gen` computation behind it (`553-559`) | Signer's root R' differs from what the emitted WOTS+ signature and path imply | invalid-wrong |
| `roots[j+1]` in the shared `Vec` between `762-767` and the read at `802-810` | Layer j+1 signs R' | invalid-wrong |
| `wots_sigs[j]` chain computation in phase 2 (`809-815`) | Emitted signature is wrong, but layer j+1 already signed the correct root | invalid, no OTS misuse (differs from path A) |
| FORS slots (`fors_direct`, `fors_split`, `sig_fors`) | `roots[0] = fors_pk_from_sig(sig_fors)` (`745`) uses the faulted bytes | valid-wrong |
| Top-layer `xmss_slots` | as in A | invalid, no OTS misuse |

**C. Cached signer, layer d-2 hit (precomputed, MRU hit, or MRU entry just built)**

| Faulted value | Effect | Signature |
|---|---|---|
| Build-time fault in a leaf or internal node X of a layer-d-2 tree (`cache.rs:198-226`, `1386-1418`, including leaf chunks crossing the pool, `252-274`) | All ancestors of X, including the stored root R', are derived from the faulted X. The top-layer key at leaf = d-2 tree index signs R' on every signature through this tree for as long as the entry lives. For signing leaves NOT under X, the emitted authentication path contains X or an ancestor-sibling derived from X, so the verifier also reaches R' | valid-wrong for a fraction 1 - 2^-(hp - height(X)) of the leaves; invalid-wrong for leaves under X |
| Post-build flip in the stored root slot `nodes[len-1]` | Top layer signs R'; emitted path still climbs to the true R | invalid-wrong, on every signature through the tree |
| Post-build flip in any other stored node | Emitted path is wrong for some leaves; top layer still signs the true R | invalid, no OTS misuse |
| `tree_index` label of an entry (`cache.rs:41`, compared at `49`, `2469`) | An entry for tree T is used for tree T'; the top-layer key at leaf T' signs the root of T | invalid-wrong |
| Layer 0..d-3 and FORS values | as in A | as in A |

**D. Top tree and key-generation values**

| Faulted value | Effect |
|---|---|
| Top-tree node at build time in `TopTreeCache::new` | Root differs from `PK.root`, constructor panics (`cache.rs:1814-1818`) |
| Top-tree node at build time in `keygen_with_cache` | The faulted root becomes `PK.root` in `sk` and `pk` (`cache.rs:2285-2291`); cached signatures from leaves not under X verify against that public key, uncached signatures recompute the true top tree and fail. No lower one-time key signs a wrong value (my analysis) |
| Stored top-tree node after build (not the root slot) | Wrong authentication path for some leaves: invalid signature only |
| Stored top-tree root slot, or `cache.pk_seed` | `matches_key` fails and the signing call panics (`cache.rs:1912-1916`, `1943-1951`) |
| Parallel keygen subtree root (`slh/parallel.rs:76-92`) | Wrong `PK.root`; later uncached signatures do not verify against it |

**FORS: same problem or harmless?**
- The FORS public key at a given (idx_tree, idx_leaf) is a fixed function of the key; the message only selects which hypertree leaf is used and which FORS leaves are opened. A faulted FORS computation therefore makes the layer-0 WOTS+ key at that leaf sign a value other than its one correct value, exactly like a faulted tree root. It is not harmless in itself.
- What differs is repeatability. To obtain the second (correct) signature under the same layer-0 key, another signature must land on the same hypertree leaf. In the deterministic variant the attacker repeats the same message (same R, same digest, same leaf). In the hedged variant with fresh `addrnd` the leaf is a function of a fresh R, so a repeat is a 2^-h event per signature (h = 63..68). The same reasoning applies to low hypertree layers: layer j has 2^(h - j*hp) distinct one-time keys in use, so the top layers (few trees, reused constantly) are where a single fault is reliably paired with a later correct signature. With `hp` = 9 the top tree has 512 leaves; with `hp` = 3 it has 8.
- "Invalid-wrong" outcomes still expose a WOTS+ signature on a wrong value in the output bytes. Whether an attacker can use them (they must also learn or infer the wrong message digits) is a question for the literature review, not something the code settles; an application that verifies before release would suppress these but not the valid-wrong ones.

### Gaps
- I did not trace individual lanes of the SIMD kernels; the classification treats "any value inside the kernel" as equivalent to the node it produces.
- Control-flow faults (skipped loop iterations, corrupted job indices or `OnceLock` state in the pool) were not analysed beyond the address/index rows above.

---

## 3. Exposure

### Takeaway
Cached trees are plain heap `Vec<[u8; N]>` owned by the `TopTreeCache` value, live as long as the caller keeps the cache (or until MRU eviction), and range from 240 bytes to about 8.4 MB for a full layer-d-2 precompute. For transient values, between 79% and 96% of an uncached signature's hash calls compute nodes that feed a root or FORS key signed by a higher one-time key; only the top layer's share (1/d of the hypertree work) is anchored by `PK.root`.

### Cited Findings
- Storage type: `top_tree: Vec<[u8; N]>`, `layer_d2: Vec<LayerD2Entry<N>>` with `nodes: Vec<[u8; N]>` (`rust/src/cache.rs:39-43`, `64-77`); built with `vec![[0u8; N]; total]` (`198`, `1386`). The struct derives `Clone, Debug, PartialEq, Eq` (`63`).
- Documented top-tree sizes: 128s 1,023 x 16 B = 16,368 B; 128f 15 x 16 B = 240 B; 192s 1,023 x 24 B = 24,552 B; 192f 15 x 24 B = 360 B; 256s 511 x 32 B = 16,352 B; 256f 31 x 32 B = 992 B (`rust/src/cache.rs:9-15`).
- Documented full layer-d-2 precompute sizes for the fast sets: 1.9 KiB (128f), 2.9 KiB (192f), 15.9 KiB (256f) (`rust/src/cache.rs:17-20`); `2^hp = 8` trees for 128f/192f, 16 for 256f (`1861-1862`).
- `memory_bytes()` reports `(top_tree.len() + sum of entry lengths) * N` (`rust/src/cache.rs:1931-1937`).
- Lifetime rules in code: precomputed entries replace `self.layer_d2` and stay until the cache is dropped or capacity is reduced (`1887-1890`, `1851-1856`); MRU entries are evicted with `pop()` when `len >= capacity` on a miss (`1994-1996`); a hit moves the entry to the front unless all `2^hp` trees are present (`1975-1981`).
- The cache "Stores only public tree nodes and `PK.seed`" and is documented as shareable across threads without synchronization (`rust/src/cache.rs:60-62`).
- Transient heap buffers in the parallel signer: `xmss_slots`, `leaf_pks`, `fors_direct`, `fors_split` are allocated before the pool dispatch (`rust/src/slh/parallel.rs:490-495`) and read after all phase-1 jobs complete (`699-763`); `roots` is published at `767` and read by phase-2 workers at `802-810`.
- Transient buffers in the serial signer: the layer signature `s` is a heap `Vec` returned by `xmss_sign` and consumed immediately by `next_message` (`rust/src/ht.rs:25-27`); `root` is a stack array (`19`).
- Parameters: SHA2/SHAKE-128s n=16,h=63,d=7,hp=9,a=12,k=14; 128f n=16,h=66,d=22,hp=3,a=6,k=33; 192s n=24,h=63,d=7,hp=9,a=14,k=17; 192f n=24,h=66,d=22,hp=3,a=8,k=33; 256s n=32,h=64,d=8,hp=8,a=14,k=22; 256f n=32,h=68,d=17,hp=4,a=9,k=35 (`rust/src/params.rs:41-46`). W = 16, LEN2 = 3 (`rust/src/params.rs:7-11`).
- The benchmark notes state that a 32-byte SHA2-128s signature uses 2,218,488 equivalent SHA-256 blocks (`bench/headroom.md`, section "Reading the SHA references").

### Inferences
- Sizes not stated in the source (my arithmetic, entry size = top-tree size): one layer-d-2 entry is 16,368 B (128s), 24,552 B (192s), 16,352 B (256s), 240 B (128f), 360 B (192f), 992 B (256f). A full precompute for the small sets would be 512 x 16,368 = 8,380,416 B (128s), 512 x 24,552 = 12,570,624 B (192s), 256 x 16,352 = 4,186,112 B (256s).
- Sensitive bytes among cached data (from section 2): after a correct build, only the N-byte root slot and the 8-byte `tree_index` of each layer-d-2 entry lead to OTS misuse when flipped; every other stored byte leads to an invalid signature or a panic. During a build, every byte of the tree under construction is sensitive.
- Exposure windows: a build-time error in a precomputed entry persists for the life of the cache and affects every signature through that tree (1/2^hp of all signatures per entry). In the parallel signer every authentication node waits in a heap slot for the remainder of phase 1, i.e. up to roughly the whole signing latency (single-digit ms for f sets to hundreds of ms for SHAKE s sets, per the timings in section 5), whereas in the serial signer an authentication node sits in the `Vec` only until the same layer's `xmss_pk_from_sig` finishes.
- Work-fraction estimate in tweakable-hash calls (F, PRF, H, T counted as one call each; my model): one XMSS tree costs `2^hp * (16*len + 1) + (2^hp - 1)`; a signature computes about one tree's worth per layer (the authentication path covers all leaves but the signing leaf, and `wots_sign` + `wots_pk_from_sig` together walk one leaf's chains); FORS costs about `3 * k * 2^a`.

| Set | len | calls per XMSS tree | hypertree (d trees) | FORS | total | FORS share | top-layer share (anchored) | share feeding a signed root or FORS key |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 128s | 35 | 287,743 | 2,014,201 | 172,032 | 2,186,233 | 7.9% | 13.2% | 86.8% |
| 128f | 35 | 4,495 | 98,890 | 6,336 | 105,226 | 6.0% | 4.3% | 95.7% |
| 192s | 51 | 418,815 | 2,931,705 | 835,584 | 3,767,289 | 22.2% | 11.1% | 88.9% |
| 192f | 51 | 6,543 | 143,946 | 25,344 | 169,290 | 15.0% | 3.9% | 96.1% |
| 256s | 67 | 274,943 | 2,199,544 | 1,081,344 | 3,280,888 | 33.0% | 8.4% | 91.6% |
| 256f | 67 | 17,183 | 292,111 | 53,760 | 345,871 | 15.5% | 5.0% | 95.0% |

  The 128s total (2.19 M calls) is consistent with the repository's 2,218,488 SHA-256 blocks once the multi-block `T_len` inputs are counted. Call counts are the same for SHAKE. For n = 24 and 32 the H and T calls use SHA-512, so time shares differ from call shares; the time-based split from measured key-generation latency is in section 5.
- With a top-tree cache the anchored top layer costs no hashing, so essentially all remaining hashing in a cached signature feeds a value signed by a one-time key.

### Gaps
- No file states how long a `TopTreeCache` is expected to live or whether it is ever serialized; I saw no serialization API in the outline of `rust/src/cache.rs:1798-2345` but did not search the `compat/` crate.
- Whether the allocator places cache `Vec`s near attacker-influenced allocations is not something the source determines.

---

## 4. Existing anchors

### Takeaway
The only integrity checks are public-key comparisons: `TopTreeCache::new` asserts the built top root equals `PK.root`, and every cached signing call asserts the cache's `PK.seed` and stored top root equal the key's. These catch a wrong top tree at construction and later corruption of exactly two stored values. Nothing checks layer-d-2 entries, lower layers, FORS, or the finished signature, and `matches_key` on this branch does not involve `SK.seed`.

### Cited Findings
- `TopTreeCache::new`: `assert_eq!(tree_root(&top_tree), pk_root, "TopTreeCache: secret key PK.root does not match computed top-tree root")` (`rust/src/cache.rs:1814-1818`); documented panic conditions at `1799-1802`.
- `matches_key`: `sk.len() == 4 * N && sk[2N..3N] == self.pk_seed && sk[3N..4N] == self.pk_root()` (`rust/src/cache.rs:1912-1916`); `pk_root()` is `&self.top_tree[self.top_tree.len() - 1]` (`1907-1909`).
- `assert_compatible` additionally asserts `N == p.n`, `self.hp == p.hp`, `self.d == p.d` (`rust/src/cache.rs:1943-1951`) and is called at the start of `precompute_layer_d2`, `sign_internal`, `sign_internal_mut`, `sign`, `sign_mut` (`1865`, `2027`, `2073`, `2131`, `2198`). Typed wrappers also assert the hash family (`1939-1941`, `2394`, `2406`).
- `keygen_with_cache` performs no comparison; it defines `PK.root` as the root it just built (`rust/src/cache.rs:2285-2291`).
- `precompute_layer_d2` and `lookup_or_populate_d2` store whatever `build_xmss_tree` returns (`rust/src/cache.rs:1873-1887`, `1986-2004`).
- The repository's own test shows the current `matches_key` does not bind `SK.seed`: after `sk[0] ^= 1`, `cache.matches_key(&sk)` is asserted true, the cached and fresh signatures agree except for the final three top-tree siblings (`rust/tests/cache_and_prehash.rs:379-394`, with the comment "A matching public half does not establish that SK.seed built the cached tree.").
- A mismatched key is rejected with a panic (`rust/tests/cache_and_prehash.rs:364-377`).
- Uncached paths contain no comparison of any computed root: `ht_sign` has no `pk_root` parameter (`rust/src/ht.rs:10-17`), the parallel signer stops climbing at layer d-2 (`leaf_pk_count = d - 1`, `rust/src/slh/parallel.rs:286`, `746`).
- No verify-after-sign: none of the signing functions cited in section 1 calls `ht_verify`, `slh_verify_internal` or `slh_verify`.
- A redundancy-checked signer existed and was removed: "Removed on 2026-11-22 at the owner's request (the fault-tolerance feature is not needed). It exists, with everything below, up to git commit `01580f6`." (`HANDOFF.md:58-61`); see section 6.

### Inferences
- Detected today: (i) any build-time error in the top tree when using `new` (panic at construction); (ii) post-build corruption of the stored top root or of `cache.pk_seed`, `cache.hp`, `cache.d` (panic on the next signing call); (iii) use of a cache with a different public key.
- Not detected, but harmless for key reuse: post-build corruption of any other top-tree node, and of non-root layer-d-2 nodes (invalid signature only, section 2 tables C and D).
- Not detected and harmful: everything marked valid-wrong or invalid-wrong in section 2, in particular a build-time error in a layer-d-2 entry (persistent, mostly valid-wrong) and a post-build flip of a layer-d-2 root slot or `tree_index`.
- `keygen_with_cache` has no anchor at all for the top tree; the comparison only happens if a cache is later rebuilt with `new` from the same key.
- Pending-PR note from the brief ("`matches_key` may additionally regenerate leaf 0 of the top tree from SK.seed"): not present on this branch; current behaviour is the two-field comparison above. Such a check would bind `SK.seed` to the cache but, by the analysis in section 2, would not detect any of the harmful cases (they all leave leaf 0 of the top tree and the top root intact).

### Gaps
- I did not check whether the `compat/` adapter adds verification or checks around signing.

---

## 5. Mitigation cost in this codebase, from the repository's benchmark numbers

### Takeaway
Verify-after-sign is cheap (about 0.1% of signing for s sets, 3-7% for f sets) but, per the repository's own earlier documentation, cannot see the valid-wrong case. One extra XMSS tree costs about one key generation: 9-13% of an uncached s-set signature and 3-5% of an f-set signature. Duplicating every non-top layer root costs 54-89% of signing, and the removed checked signer was documented at "a little under twice the hashing". Recomputing with the portable SHA-2 kernel instead of the SIMD kernel multiplies the recomputation by roughly 8-10x on Apple M5 Ultra and about 13-17x on EPYC 9R45.

### Cited Findings
Deterministic signing, 32-byte message, median nanoseconds, feature `platform-sha2`, single thread; `library_median_ns` column of `bench/results/peers-optimized/workloads.csv` (rows `cpu,32,<set>,{keygen,sign,verify}`). `apple` = Apple M5 Ultra, `c8a` = AMD EPYC 9R45 (processor names per `README.md:117-125` and `bench/headroom.md` table).

| Set | apple keygen (ms) | apple sign (ms) | apple verify (us) | c8a keygen (ms) | c8a sign (ms) | c8a verify (us) |
|---|---:|---:|---:|---:|---:|---:|
| SHA2-128s | 4.241 | 33.059 | 38.4 | 2.911 | 22.229 | 34.6 |
| SHA2-128f | 0.0668 | 1.706 | 110.2 | 0.0482 | 1.421 | 91.6 |
| SHA2-192s | 6.598 | 73.479 | 73.3 | 4.421 | 48.527 | 66.9 |
| SHA2-192f | 0.1039 | 3.156 | 176.7 | 0.0695 | 2.544 | 158.5 |
| SHA2-256s | 4.413 | 72.252 | 100.1 | 2.890 | 45.573 | 101.8 |
| SHA2-256f | 0.2768 | 6.532 | 184.7 | 0.1812 | 4.713 | 177.2 |
| SHAKE-128s | 22.775 | 174.719 | 183.5 | 10.027 | 76.216 | 102.1 |
| SHAKE-128f | 0.3553 | 8.380 | 579.1 | 0.1545 | 3.737 | 261.0 |
| SHAKE-192s | 35.901 | 326.172 | 263.0 | 14.282 | 136.979 | 144.9 |
| SHAKE-192f | 0.5199 | 13.782 | 768.3 | 0.2243 | 5.892 | 369.5 |
| SHAKE-256s | 22.367 | 273.999 | 385.9 | 9.467 | 112.935 | 196.0 |
| SHAKE-256f | 1.374 | 28.697 | 848.0 | 0.5889 | 11.911 | 386.6 |

- The same Apple numbers appear in the README performance table (`README.md:135-148`).
- Portable versus platform builds, SHA-2 only, 32-byte signing, from `bench/results/platforms/summary.csv` (columns `machine,message_bytes,build,set,operation,median_ns,...,paired_speedup_vs_portable`):
  - apple portable sign: 128s 306.596 ms, 128f 14.954 ms, 192s 545.628 ms, 192f 25.032 ms, 256s 492.644 ms, 256f 50.234 ms.
  - apple platform sign: 128s 30.132 ms (paired speedup 10.1588), 128f 1.513 ms (9.9212), 192s 67.020 ms (8.1434), 192f 2.914 ms (8.5112), 256s 64.445 ms (7.6505), 256f 6.054 ms (8.3272).
  - c8a portable sign: 128s 371.059 ms, 128f 17.931 ms, 192s 673.555 ms, 192f 30.047 ms, 256s 597.851 ms, 256f 61.524 ms.
- `bench/platforms.md` (Measurements table) gives, for SHA2-128s: Apple M5 Ultra portable 306.6 ms vs platform 30.1 ms; C8a EPYC 9R45 portable 371.1 ms vs platform 65.1 ms; "Signing speedup, all sets" 7.65-10.16x (Apple) and 4.20-5.72x (C8a). That table predates the later x86 kernels: `bench/headroom.md` lists EPYC 9R45 128s signing at 21.67 ms.
- `bench/platforms.md` ("Build decisions"): on the M5 Ultra "the median signing times were within 2% of the ordinary Arm hardware build", and on x86-64 "the earlier `hw-sha2` build used the portable code".
- Parallel signing: "On the M5 Ultra, SHA2-128s deterministic signing of 32 bytes went from 32.85 ms to 4.44 ms using up to eight CPU threads" (`bench/results/parallel/README.md`, "Where the time went").
- The removed checked signer: "Costs a little under twice the hashing of `slh_sign_internal`." (`git show 01580f6:rust/src/slh.rs`, lines 85-86).
- `keygen_with_cache` is documented as capturing the top tree "at zero extra hash cost compared to uncached key generation" (`rust/src/cache.rs:2264-2265`), and the cache as eliminating "1/d of the hypertree work on every signature" (`6`).

### Inferences
All percentages are my arithmetic on the table above. Model: one XMSS tree build costs about one key generation (key generation is exactly the top tree, `rust/src/slh.rs:30-36`); an uncached signature costs about d trees plus FORS. Time-based hypertree share = d x keygen / sign.

**Time split of an uncached signature (d x keygen / sign; remainder is FORS and message hashing)**

| Set | d | apple hypertree share | apple remainder | c8a hypertree share | c8a remainder |
|---|---:|---:|---:|---:|---:|
| SHA2-128s | 7 | 29.69/33.06 = 89.8% | 10.2% | 20.38/22.23 = 91.7% | 8.3% |
| SHA2-128f | 22 | 1.470/1.706 = 86.1% | 13.9% | 1.061/1.421 = 74.7% | 25.3% |
| SHA2-192s | 7 | 46.19/73.48 = 62.9% | 37.1% | 30.95/48.53 = 63.8% | 36.2% |
| SHA2-256f | 17 | 4.706/6.532 = 72.0% | 28.0% | 3.080/4.713 = 65.4% | 34.6% |
| SHAKE-128s | 7 | 159.4/174.7 = 91.2% | 8.8% | 70.19/76.22 = 92.1% | 7.9% |
| SHAKE-128f | 22 | 7.817/8.380 = 93.3% | 6.7% | 3.399/3.737 = 91.0% | 9.0% |
| SHAKE-192s | 7 | 251.3/326.2 = 77.0% | 23.0% | 99.97/136.98 = 73.0% | 27.0% |
| SHAKE-256f | 17 | 23.36/28.70 = 81.4% | 18.6% | 10.01/11.91 = 84.1% | 15.9% |

**(a) Verify-after-sign = verify / sign**

| Set | apple | c8a |
|---|---:|---:|
| SHA2-128s | 0.0384/33.059 = 0.12% | 0.0346/22.229 = 0.16% |
| SHA2-128f | 0.1102/1.706 = 6.5% | 0.0916/1.421 = 6.4% |
| SHA2-192s | 0.0733/73.479 = 0.10% | 0.0669/48.527 = 0.14% |
| SHA2-192f | 0.1767/3.156 = 5.6% | 0.1585/2.544 = 6.2% |
| SHA2-256s | 0.1001/72.252 = 0.14% | 0.1018/45.573 = 0.22% |
| SHA2-256f | 0.1847/6.532 = 2.8% | 0.1772/4.713 = 3.8% |
| SHAKE-128s | 0.1835/174.719 = 0.11% | 0.1021/76.216 = 0.13% |
| SHAKE-128f | 0.5791/8.380 = 6.9% | 0.2610/3.737 = 7.0% |
| SHAKE-192s | 0.2630/326.172 = 0.08% | 0.1449/136.979 = 0.11% |
| SHAKE-192f | 0.7683/13.782 = 5.6% | 0.3695/5.892 = 6.3% |
| SHAKE-256s | 0.3859/273.999 = 0.14% | 0.1960/112.935 = 0.17% |
| SHAKE-256f | 0.8480/28.697 = 3.0% | 0.3866/11.911 = 3.2% |

  Against the parallel signer the ratio is higher because verification is single-threaded: Apple SHA2-128s 0.0384/4.44 = 0.9%.

**(b) Recompute only the layer-d-2 root a second time (one extra tree = keygen / sign of an uncached signature)**

| Set | apple | c8a |
|---|---:|---:|
| SHA2-128s | 4.241/33.059 = 12.8% | 2.911/22.229 = 13.1% |
| SHA2-128f | 0.0668/1.706 = 3.9% | 0.0482/1.421 = 3.4% |
| SHA2-192s | 6.598/73.479 = 9.0% | 4.421/48.527 = 9.1% |
| SHA2-192f | 0.1039/3.156 = 3.3% | 0.0695/2.544 = 2.7% |
| SHA2-256s | 4.413/72.252 = 6.1% | 2.890/45.573 = 6.3% |
| SHA2-256f | 0.2768/6.532 = 4.2% | 0.1812/4.713 = 3.8% |
| SHAKE-128s | 22.775/174.719 = 13.0% | 10.027/76.216 = 13.2% |
| SHAKE-128f | 0.3553/8.380 = 4.2% | 0.1545/3.737 = 4.1% |
| SHAKE-192s | 35.901/326.172 = 11.0% | 14.282/136.979 = 10.4% |
| SHAKE-192f | 0.5199/13.782 = 3.8% | 0.2243/5.892 = 3.8% |
| SHAKE-256s | 22.367/273.999 = 8.2% | 9.467/112.935 = 8.4% |
| SHAKE-256f | 1.374/28.697 = 4.8% | 0.5889/11.911 = 4.9% |

  Relative to a cached signature the percentage is larger, since the cache removes one tree (top only) or two trees (top and d-2 hit) from the denominator. Estimated Apple SHA2-128s d-2-hit signing: 33.06 - 2 x 4.24 = 24.6 ms, so a per-signature tree recomputation would add 4.24/24.6 = 17% and cancel the layer-d-2 cache's saving entirely. A per-signature full recomputation only makes sense on a miss; on a hit the cheap option is the consistency check in section 6.

**(c) Recompute every layer root below the top by an independent route ((d-1) x keygen / sign); the top root is already known as `PK.root`**

| Set | apple | c8a |
|---|---:|---:|
| SHA2-128s | 6 x 4.241 = 25.45 / 33.06 = 77% | 17.47/22.23 = 79% |
| SHA2-128f | 21 x 0.0668 = 1.403 / 1.706 = 82% | 1.013/1.421 = 71% |
| SHA2-192s | 39.59/73.48 = 54% | 26.53/48.53 = 55% |
| SHA2-256f | 16 x 0.2768 = 4.429 / 6.532 = 68% | 2.899/4.713 = 62% |
| SHAKE-128s | 136.65/174.72 = 78% | 60.16/76.22 = 79% |
| SHAKE-128f | 7.461/8.380 = 89% | 3.245/3.737 = 87% |
| SHAKE-192s | 215.4/326.2 = 66% | 85.69/136.98 = 63% |
| SHAKE-256f | 21.98/28.70 = 77% | 9.423/11.91 = 79% |

  Adding an independent FORS public-key computation (all k trees in full, roughly the FORS remainder in the split table) brings the total to roughly +90-100%, matching the removed signer's "a little under twice the hashing".

**(d) Build each layer-d-2 cache entry twice**
- One extra tree build per entry, i.e. about one key generation per entry.
- Full precompute (2^hp entries), extra time on Apple M5 Ultra: 128f 8 x 0.0668 = 0.53 ms; 192f 8 x 0.104 = 0.83 ms; 256f 16 x 0.277 = 4.4 ms; 128s 512 x 4.241 = 2.17 s; 192s 512 x 6.598 = 3.38 s; 256s 256 x 4.413 = 1.13 s. SHAKE: 128f 2.8 ms; 256f 22 ms; 128s 11.7 s; 192s 18.4 s; 256s 5.7 s. On c8a: SHA2-128f 0.39 ms, SHA2-256f 2.9 ms, SHA2-128s 1.49 s, SHAKE-128s 5.1 s. These are one-time costs that double the existing precompute time.
- MRU: one extra key generation per miss. A miss already costs one tree build plus the rest of the signature, so the relative overhead of the miss is at most the percentage in table (b) relative to an uncached signature (for example +12.8% for Apple SHA2-128s) and zero on hits.
- If the second build uses a different kernel or route than the first, a build-time error is detected unless both routes are corrupted identically.

**(e) Recompute with the portable kernel instead of the SIMD kernel**
- SHA-2 portable / platform signing ratio, Apple (same benchmark snapshot, `paired_speedup_vs_portable`): 128s 10.2x, 128f 9.9x, 192s 8.1x, 192f 8.5x, 256s 7.7x, 256f 8.3x.
- SHA-2 portable / platform on c8a: the portable rows (371.06, 17.93, 673.55, 61.52 ms) divided by the current platform numbers (22.23, 1.421, 48.53, 4.713 ms) give 16.7x (128s), 12.6x (128f), 13.9x (192s), 13.1x (256f). These mix two benchmark campaigns; the same-campaign ratio in `bench/platforms.md` is 4.20-5.72x, measured before the wider x86 kernels.
- Applying the ratio to option (b): one portable tree recomputation costs about 12.8% x 10.2 = 130% of an Apple SHA2-128s signature, 3.9% x 9.9 = 39% for SHA2-128f, 9.0% x 8.1 = 73% for SHA2-192s, 4.2% x 8.3 = 35% for SHA2-256f. On c8a with the cross-campaign ratios: 13.1% x 16.7 = 219% (128s), 3.4% x 12.6 = 43% (128f), 9.1% x 13.9 = 127% (192s), 3.8% x 13.1 = 50% (256f).
- Applying it to option (d): a second, portable build of the 8-entry SHA2-128f precompute on Apple costs about 0.53 ms x 9.9 = 5.3 ms once; of the 16-entry SHA2-256f precompute about 4.4 ms x 8.3 = 37 ms once.
- On AArch64 a cheaper diverse pair exists in principle (four-lane `hw-sha2` kernel versus the wider `platform-sha2` kernels), and the notes say the two were within 2% of each other on the M5 Ultra for signing, but they share the same SHA instructions.

### Gaps
- No rust-pq benchmark of cached signing (top-tree only, d-2 hit, MRU miss), of `TopTreeCache::new`, or of `precompute_layer_d2` was found in `README.md`, `bench/*.md` or `bench/results/*/README.md`; `bench/results/apple-replay/cached.csv.gz` is described as "Cached and threaded samples" for the Conduition peer comparison (`bench/results/apple-replay/README.md`) and I did not decompress it. Cached-path costs above are derived from key-generation latency.
- No portable-versus-platform table for SHAKE was found. `bench/merged.md` reports a 5.0-6.5x speedup, but that is the specialised Keccak permutation against an older permutation "with the same merged caller", not portable against SIMD. As a loose upper reference only, RustCrypto's SHAKE-128s signing is 697.0 ms versus 174.7 ms on Apple (`README.md:144`), a factor of 4.0.
- Hedged-signing timings (`sign_hedged` rows exist in `workloads.csv`) and 1 MiB-message rows were not used.
- The tree-equals-keygen model ignores `fors` batching differences and the fact that authentication-path computation omits one leaf per layer; the error is small relative to the uses above.

---

## 6. Where a second, independent computation path already exists

### Takeaway
Three independent routes to the same values already exist in the tree: `xmss_pk_from_sig` on emitted bytes, `xmss_node` / `build_xmss_tree` from the secret seed, and the parallel signer's leaf-key-plus-climb. Portable kernels are public and callable next to every SHA-2 SIMD kernel, and `cache.rs` carries its own scalar SHAKE implementation. A checked signer that paired two of these routes existed until commit `01580f6` and had Lean soundness and completeness theorems.

### Cited Findings
- Route 1, from the signature as a verifier would: `xmss_pk_from_sig` (`rust/src/xmss.rs:113-123`), `fors_pk_from_sig` (`rust/src/fors.rs:140-218`, `#[inline(never)]` at `139`).
- Route 2, from the secret seed as key generation would: `xmss_node(sk_seed, 0, p.hp, ...)` (`rust/src/xmss.rs:16-48`, `#[inline(never)]`), `build_xmss_tree` (`rust/src/cache.rs:187-227`, `1376-1419`).
- Route 3, leaf public key plus climb in the parallel signer (`rust/src/slh/parallel.rs:553-559`, `746-763`).
- The cached signer's miss branch and the uncached serial signer compute the layer-d-2 root by route 1 (`rust/src/cache.rs:346-347`; `rust/src/ht.rs:40`); the hit branch reads the stored root produced by route 2 (`rust/src/cache.rs:344`).
- The removed checked signer combined routes 1 and 2 per layer: `root_a = xmss_pk_from_sig(p, leaf, &s, &msg_b, ...)`, `root_b = if j + 1 < p.d { xmss_node(sk_seed, 0, p.hp, seed, adrs) } else { *pk_root }`, compare, sign `msg_a`, recompute with `msg_b` (`git show 01580f6:rust/src/ht.rs`, lines 53-89). Its doc comment: "each root is computed by two routes that share no work, from the XMSS signature as a verifier would (`a`) and from the secret seed as key generation would (`b`), and compared before the next layer uses it. The top root is known in advance: it is `PK.root`." and "Each layer signs the `a` value and recomputes the root with the `b` value as the message, so a value damaged between its check and its use is caught one layer up." (same file, lines 40-49). The FORS pair was `fors_pk_from_sig` versus a `fors_pk_gen` (`git show 01580f6:rust/src/slh.rs`, lines 105-108). `HANDOFF.md:61-87` lists everything removed with it, including `lean/Spec/Checked.lean` and the theorems `htSignChecked_sound` / `_complete`, `slhSignInternalChecked_sound` / `_complete`, `slhSignChecked_sound` / `_complete`.
- The README at that commit described it as: "Optional guard against faults. `try_sign_checked` computes each value that a one-time key ... detects the published fault attack on this family. RustCrypto's crate and OpenSSL do not do this, and the default signing methods do not either. What is proved about it is listed above; that it detects faults is an argument, not a theorem." (`git grep` output for `01580f6:README.md:199-203`; middle of the sentence not captured).
- Portable kernels callable alongside the accelerated ones:
  - `sha256::compress_portable` is `pub` (`rust/src/sha256.rs:66`); `sha256::compress` selects hardware or portable (`54-62`), and on x86-64 with `platform-sha2` is a different function using the RustCrypto backend (`1020-1030`).
  - `sha512::compress_portable` is `pub` (`rust/src/sha512.rs:88`); dispatching `compress` at `76` and `411`.
  - `hash::chain_blocks_portable` is `pub` (`rust/src/hash.rs:100`); `chain_blocks` tries `sha256::hw::chain_blocks` first under `hw-sha2` (`87-96`).
  - Unit tests already build a portable reference tree from these: `ref_wots_pk` / `ref_node` using `chain_blocks_portable`, compared with `xmss_node` for heights 0..3 (`rust/src/xmss/arm.rs:163-211`); the AVX-512 WOTS+ recovery is compared with `chain_blocks_portable` (`rust/src/wots/wide.rs:18-66`).
  - SHAKE in `cache.rs`: scalar `wots_pk_gen_portable` (`rust/src/cache.rs:1121-1134`), scalar branch of `xmss_node` (`1229-1236`), `fors_node_portable` (`1276`), alongside the `simd` submodule selected by `simd::available::<N>()` (`1226-1228`, `530-532`).
  - The keygen/sign `xmss_node` has a scalar FIPS fallback below the SIMD dispatch (`rust/src/xmss.rs:40-47`), but no public entry that forces it.
- Dispatch is by runtime feature test inside each function, not by a function pointer or trait: for example `crate::sha256::arm_wide::available()` (`rust/src/xmss.rs:24`, `rust/src/wots.rs:57`), `crate::sha256::x86::avx512_available()` (`rust/src/xmss.rs:20`), `super::batch::available::<N>()` (`rust/src/xmss.rs:36`).
- Features: `hw-sha2 = []`, `platform-sha2 = ["hw-sha2", "dep:sha2-platform", "dep:cpufeatures"]`, `parallel = ["platform-sha2", "dep:zeroize"]` (`rust/Cargo.toml`). The default build forbids `unsafe` (`rust/src/lib.rs:34`); the proofs "cover the default and `hw-sha2` builds" (`rust/src/lib.rs:33`).
- Inlining attributes: `xmss_node` `#[inline(never)]` (`rust/src/xmss.rs:16`); `fors_pk_from_sig` `#[inline(never)]` (`rust/src/fors.rs:139`); `slh_sign_internal` and `slh_keygen_internal` `#[inline(never)]` (`rust/src/slh.rs:21`, `94`); `tree_root` and `level_offset` `#[inline(always)]` (`rust/src/cache.rs:81`, `104`); `append_auth_path` `#[inline]` (`94`); `sha256::compress` and `compress_portable` `#[inline]` (`rust/src/sha256.rs:53`, `65`). `xmss_pk_from_sig`, `climb`, `wots_pk_from_sig`, `build_xmss_tree` carry no inline attribute (`rust/src/xmss.rs:85`, `113`; `rust/src/wots.rs:87`; `rust/src/cache.rs:187`).

### Inferences
- Cheap cross-check on a cached d-2 hit: run `xmss_pk_from_sig` on the layer-d-2 signature just emitted and compare with `tree_root(d2_tree)` before the top layer signs. Cost is about one layer of verification, i.e. roughly verify/d (Apple SHA2-128s: 38.4 us / 7 = about 5.5 us, 0.02% of signing; SHA2-128f: 110.2 us / 22 = about 5 us, 0.3%). By the tables in section 2 this catches post-build corruption of the root slot, a mislabelled `tree_index`, and corrupted stored siblings on the path in use; it does not catch a build-time error for leaves not under the faulted node, because the stored tree is self-consistent there. The miss branch already has this shape (`cache.rs:346-347`).
- A build-time error in a cached tree needs a second build by another route (option (d) in section 5) or a per-use recomputation.
- In the uncached parallel signer, routes 1 and 3 are both available for every layer: after phase 2, `xmss_pk_from_sig(wots_sigs[j] ‖ auth)` could be compared with `roots[j+1]`. That detects the invalid-wrong rows of table B (faulted `leaf_pks`, faulted `roots`), but not a faulted authentication node, which both routes share.
- Only route 2 (full tree from the seed, about one key generation per layer) is independent of the authentication nodes; that is why the removed signer cost nearly 2x.
- Would the compiler merge a duplicated call? My assessment, not verified on generated code: `xmss_node` is `#[inline(never)]` and returns `[u8; N]` through an out-pointer, so two calls with identical arguments are separate calls writing to separate slots, and LLVM merges such calls only if it can infer the callee has no side effects and treat the calls as equivalent; that inference is not something the source controls. Two textually identical inlined computations (for example two `tree_root` reads, or two calls to a small `#[inline]` hash helper on the same inputs) can be merged by common-subexpression elimination, and a comparison of a value with a copy of itself can be folded away. A robust duplicate should therefore use a different route or kernel (as the removed signer did), or an optimisation barrier, and its presence should be confirmed in the binary. The repository already has binary-level tooling for that kind of check (section 7).
- Using the portable kernel as the second route has the side benefit of hardware diversity (scalar integer unit versus SHA/AVX-512/NEON units), at the cost multipliers in section 5(e).

### Gaps
- I did not inspect LLVM IR or assembly, so the merging question is unanswered empirically.
- I did not read `fors_pk_gen` at `01580f6` or the Lean statements in `lean/Spec/Checked.lean` at that commit; only their names from `HANDOFF.md`.

---

## 7. Existing verification assets (Lean proofs, tests, harnesses)

### Takeaway
The Lean development proves that cached and parallel signing return exactly the FIPS 205 signature bytes, but always under a hypothesis that the cache contents are the FIPS tree nodes (`CacheValid`) and that memory and the worker pool behave as modelled. A memory fault falsifies those hypotheses, so the theorems are silent about it; the README says so. The same development already contains the invariant (`CacheValid`, `Built`), constructor and mutation theorems, and mutation-test scripts on which a fault-detection statement could be built, and git history contains a previously proved checked signer.

### Cited Findings

**Cache validity invariant**
- `structure CacheValid (c : TopTreeCache N) (p : Spec.Params) (sk_seed pk_seed : Spec.Bytes) : Prop` with fields `hp_eq`, `d_eq`, `pk_seed_eq`, `top_len`, `top_built : slhdsa.cache.Built (deref c.top_tree) p sk_seed pk_seed (layerAdrs (p.d - 1) 0)`, and `d2_built : ∀ e ∈ c.layer_d2.val, e.nodes.length = treeSize p.hp ∧ slhdsa.cache.Built (deref e.nodes) p sk_seed pk_seed (layerAdrs (p.d - 2) e.tree_index.val)` (`lean-hw/Cachepath/EndToEnd.lean:83-94`). Its doc comment: "By `slhdsa.cache.constructed`, this binds every reachable node in `top_tree` and `layer_d2` to FIPS 205 Algorithm 9 (`Spec.xmssNode`) under `(p, sk_seed, pk_seed)`." (`75-82`).
- `built_root_eq_fips`: under `Built`, the last element of the tree equals `Spec.xmssNode p sk_seed 0 p.hp pk_seed a` (`lean-hw/Cachepath/EndToEnd.lean:60-71`); `top_root_eq_fips` for the top tree (`98-103`).

**Cached signing theorems**
- `theorem sign_cached_spec ... (hk : Spec.KeyOk (familyParams p c.family) (bytes sk.val)) (hc : CacheValid c (familyParams p c.family) (Spec.block ... (bytes sk.val) 0) (Spec.block ... (bytes sk.val) 2)) : cache.sign_cached p m ctx sk rnd c ⦃ sig => sig.map (fun v => bytes v.val) = Spec.slhSign (familyParams p c.family) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes rnd.val) ⦄` (`lean-hw/Cachepath/Public.lean:117-125`). Other hypotheses: `sk.length = 4*N.val`, a message-length `Room` bound for SHA-2, and the type-class `Closed.DispatchCorrect backend N`.
- `theorem precompute_spec ... (hc : CacheValid c ...) (sha : c.family = .Sha2 → TreeKernel b.sha2 ...) (shake : c.family = .Shake → TreeKernel b.shake ...) : cache.TopTreeCache.precompute_layer_d2 c p sk ⦃ out => CacheValid out P ... ∧ out.family = c.family ∧ out.layer_d2_capacity.val = max c.layer_d2_capacity.val (2^p.hp.val) ∧ ∀ idx : U64, idx.val < 2^p.hp.val → ∃ h : idx.val < out.layer_d2.length, out.layer_d2.val[idx.val].tree_index = idx ⦄` (`lean-hw/Cachepath/Precompute.lean:79-92`), documented as "Every layer d-2 index has a correct tree in its direct lookup slot. Precomputation preserves the key binding" (`77-78`).
- `theorem sign_cached_mut_spec ... (build : BuildersCorrect (N:=N) p c.family) ... (hc : CacheValid c ...) : cache.sign_cached_mut p m ctx sk rnd c ⦃ out => MutPost p c m ctx sk (bytes rnd.val) out ⦄` (`lean-hw/Cachepath/PublicMut.lean:194-203`).
- MRU mutation postcondition `Post`: "The returned slice is valid at the requested tree, and every resident entry still satisfies the key-specific invariant after mutation", i.e. `CacheValid result.2 p sk pk ∧ ... ∧ (∀ s, result.1 = some s → s.length = treeSize p.hp ∧ slhdsa.cache.Built s p sk pk (layerAdrs (p.d - 2) key.val))` (`lean-hw/Cachepath/Mutation.lean:11-19`).
- End-to-end session: `theorem seeded_roundtrip` states that `keygen` with the cache builders, optional `precompute_layer_d2` (`eager : Bool`), `sign_cached`, then the native `slh_verify` returns `ok true`; its doc: "The public native verifier accepts the actual cached signature with either native cache constructor, including eager preparation of the layer-d−2 tree." Inside the proof, `CacheValid` is obtained from the constructor specification (`keygen_spec`, `g.valid`) and preserved by `precompute_spec` (`lean-hw/Armwide/CachedRoundTrip.lean:10-21`, `27-39`).
- Public entry with lookup: `theorem lookup_fields ... (valid : CacheValid cache (Public.familyParams p cache.family) (bytes sk.val) (bytes pk.val)) : lookupFields p cache sk pk r d ⦃ (f,hit) => ReadyFields p f cache.top_tree.deref hit ∧ ... ⦄`, where `ReadyFields` carries `topTree : cachedTree ...` and `hitTree : ∀ t, hit = some t → cachedTree ...` (`lean-hw/Parallel/CacheMessageEntry.lean:8-15`, `50-55`).
- README-level description: "For a valid secret key and compatible cache, the public entry theorem follows the cache lookup and proves the worker input bounds and top-tree identity on both hits and misses." and the target "every successful public cached-signing return, starting with a cache and matching key produced by the supported constructors, returns the FIPS bytes" (`lean-hw/Parallel/README.md`, sections "Replay" and "What would close the production cached-signing proof?"). That file also lists as outstanding: "establishing the cache contents from their construction".

**Parallel signer: per-job value and publication contracts**
- "Lean proves that a signing execution satisfying the worker model produces the FIPS 205 signature bytes ... computes each layer's WOTS message from the preceding XMSS root, and places WOTS signatures in layer order after all jobs join." (`lean-hw/Parallel/README.md`, first paragraph).
- Schedule independence: `theorem joined ... (run : Run n writes n [] cells) (s : S) (v : V) : cells s = some v ↔ ∃ j < n, (s,v) ∈ writes j` and `theorem interleavings ... (left : Run n writes n [] a) (right : Run n writes n [] b) : a = b` (`lean-hw/Parallel/Cached.lean:49-55`). README description: "any two normally joined schedules with the same jobs publish identical slot values, assuming unique tickets, successful single-assignment writes and a drained job queue. The replay models the hash primitives and takes valid cached trees as inputs." (`lean-hw/Parallel/README.md`).
- Runtime interface assumed by the session theorems: `structure CacheRuntime` with field `joined ... : join limit xmss fors jobs ⦃ heap => ∃ workers, 0<workers ∧ workers≤limit ∧ Reach jobs workers heap ∧ ¬∃ next, Step jobs heap next ⦄` (`lean-hw/Parallel/CacheRuntime.lean:14-23`).
- Stated memory assumptions: "The proof assumes that the log describes the execution, the callback observations match the logged edges, and the memory observations obey the coherence and visibility rules."; "The theorem still requires the flag ordering and a reads-from witness for each byte."; "The machine still supplies the coherent dispatch, the actual setter history, valid allocations and physical read sources." (`lean-hw/Parallel/README.md`).
- Top-level README: "With a signing pool enabled, Lean computes each layer root, signs it with the native WOTS routine, and proves that the published signatures and authentication nodes produce the FIPS signature for every maximal normal execution of the modeled ticket ..." (`README.md:20`), and "Lean proves that every joined worker schedule in the model yields the FIPS 205 signature bytes" (`README.md:185`).

**Other Lean assets**
- Default-build headline theorems: `keygen_correct`, `sign_internal_correct`, `verify_internal_correct`, `sign_correct`, `verify_correct` and the completeness family `complete`, `complete_internal`, `api_complete_sign` ("for a key from key generation, the signature that signing returns is accepted by verification") (`README.md:43-49`, `66-69`).
- Directories present: `lean/Facade.lean` and `lean/Facade/` (public API proofs; `README.md:354`), `lean/Spec/` (FIPS 205 transcription plus Apple/Arm witness files such as `AppleInternalSignerWitness.lean`, `ArmRootComparison.lean`), `lean-hw/Cachepath/` (about 95 files: `Constructor`, `Construction`, `Precompute`, `Mutation`, `Public`, `PublicMut`, `EndToEnd`, `ShakeEndToEnd`, builders, native verifier), `lean-hw/Cacheops/` (`Funs.lean` 906 lines, extracted cache code), `lean-hw/Cachesearch/` (`Proof.lean` 85 lines), `lean-hw/Armwide/Cached*.lean`, `lean-hw/Parallel/Cache*.lean` (about 100 files).
- `security/`: Lean security reductions (`Link`, `Reduction`, `E2E`, `Ideal` and the multi-set `MLink`, `MReduction`, `ME2E`, `MIdeal`), "Machine-checked security results for the six SHA-2 and six SHAKE parameter sets ... attached to the verified Rust crate `../rust`" (`security/README.md:1-12`). `security-hw/` has no proof sources; it compiles the same files against the `hw-sha2` translation (`security-hw/README.md:1-13`). `security/STATUS.md:215` and `431` list side channels among what is outside those statements.
- Removed but recoverable: the checked-signer specification and theorems listed in `HANDOFF.md:61-87` (present up to commit `01580f6`).

**Test and harness infrastructure**
- `rust/tests/cache_and_prehash.rs`: per-set tests for all twelve sets via `test_all_twelve!` (`345-358`); `cache_rejects_mismatched_key` (`364-377`); `cached_equivalence_requires_the_original_tree_seed` (`379-394`); `cache_matches_nist_acvp_vectors` (`396-`); `typed_signers_reject_a_cache_from_the_other_hash_family` (`468`).
- `rust/tests/rustcrypto.rs`: byte-for-byte agreement with RustCrypto `slh-dsa` 0.2.0-rc.5 on keys, signatures and encodings (`README.md:99-102`). `rust/tests/acvp.rs`: NIST ACVP vectors. `rust/tests/parallel_engine.rs`: batch-verify edge cases, all twelve sets, a concurrent-callers stress test (`9`, `108`, `155`). `rust/tests/compress.rs`, `rust/tests/shake256.rs`.
- In-crate differential tests of SIMD against portable code: `rust/src/xmss/arm.rs:163-211`, `rust/src/wots/wide.rs:18-66`; pool tests including `parallel_work_queue_and_scrub_preserve_results` (`rust/src/pool.rs:467`).
- `TopTreeCache` fields are private and there is no public mutator of tree contents (`rust/src/cache.rs:64-77`, API at `1798-2258`); the type is `Clone` and `PartialEq` (`63`).
- Mutation-test precedent for the cached signer: "Eight mutation tests exercise the ticket stride, cached root, siblings, lane order, recursion, sponge layout and authentication-path offset." (`lean-hw/Parallel/README.md`, linking `scripts/parallel-proof/cached_mutations.py` and `scripts/parallel-proof/cached.py`). Scripts named `check-cache-mutation.py`, `check-cache-scalar-mutations.py`, `check-cache-prefix-mutation.py`, `check-cache-construction.py`, `check-cache-precompute.py`, `check-cache-endtoend.py`, `check-arm-cached-signer.py` exist under `scripts/`.
- `ct-evidence/`: "a standalone cargo package ... that collects evidence, not proof, that the machine code rustc emits for the `slhdsa` crate ... has secret-independent control flow, memory-access addresses and timing"; it has a `cttrace` tool with an `hwcheck` mode comparing "emulated output equal to native on every row"; results recorded for the single-set crate at commit `26aa3d8`, and on the six-set crate "only `cttrace hwcheck` has been run" (`ct-evidence/README.md:1-20`). It contains `scripts/disasm_check.py` and dudect scripts.
- `scripts/apple-binary/`: 33 files (for example `hypertree.py`, `pure_sign.py`, `signer_witness.py`, `keygen_witness.py`, `cache_single.py`, `check.py`) forming the symbolic replay of the linked Apple binary referenced by the `lean/Spec/Apple*Witness.lean` files; many are modified in the current working tree (git status).
- CI workflow file `.github/workflows/apple-binary.yml` is untracked in the working tree (git status).

### Inferences
- Hypotheses a memory or computation fault violates:
  - `CacheValid.top_built` / `d2_built` (`EndToEnd.lean:89-94`) for any corruption of stored nodes after construction; `sign_cached_spec` then says nothing.
  - For a fault during construction, the constructor and `precompute_spec` theorems themselves do not apply, since they are statements about the fault-free semantics of the extracted code together with `TreeKernel` / `BuildersCorrect` hypotheses on the kernels.
  - In the parallel proofs: "successful single-assignment writes", the reads-from witness per byte, and the coherence/visibility rules; a flipped slot value is a read that does not return the written value.
  - For hardware kernels: the instruction model equals the processor's behaviour (`README.md:316`).
  - In plain terms the standing assumption is "the cache was built by a supported constructor and is unchanged, and every read returns what was last written".
- Proof assets that a fault-detection argument could reuse: `built_root_eq_fips` (the stored root equals `Spec.xmssNode`), the FIPS correctness of `xmss_pk_from_sig` and `xmss_node` already proved for the default and `hw-sha2` builds, and the removed `htSignChecked_sound` / `_complete` development as a template for "returns `Some` only if both routes agree, and then equals the FIPS signature".
- Fault simulation in tests currently has no hook: an integration test cannot alter a cached node. Options visible from the code are an in-crate `#[cfg(test)]` module in `cache.rs` (fields are module-private, so tests there can mutate them), or modelling the mutation in the existing Python replays (`cached_mutations.py` already mutates the "cached root" and "siblings").
- The `ct-evidence` emulator-based tracer and the `scripts/apple-binary` symbolic replay operate on compiled code, so they are natural places to check that a duplicated computation survives optimisation (section 6) or to inject a bit flip at a chosen instruction; neither does this today as far as I read.

### Gaps
- I did not open `lean/Facade.lean`, `lean/Spec/*.lean`, `lean-hw/Armwide/CachedSession.lean`, `lean-hw/Parallel/CacheParallelSession.lean`, `lean-hw/Parallel/Fused.lean` or `lean-hw/Parallel/Multicore.md` beyond listing theorem names; statements quoted above are from the files cited.
- The definition of `slhdsa.cache.Built`, `TreeKernel` and `BuildersCorrect` was not read.
- I did not read `rust/tests/cache_and_prehash.rs:100-279`, so I cannot state exactly which cached-versus-uncached equalities the per-set tests assert.
- I did not read the contents of `ct-evidence/src`, `scripts/apple-binary/*.py`, or `scripts/parallel-proof/cached_mutations.py`; descriptions are from READMEs and file names.

---

## 8. What the repository already says about fault attacks

### Takeaway
The repository consistently places faults out of scope: the README and the constant-time status file each say nothing is proved or claimed "about a disturbed computation". It makes no fault-resistance claim. It did ship an optional fault-check signer until 2026-11-22, removed "at the owner's request (the fault-tolerance feature is not needed)". Earlier research notes in the repository already identify grafting-tree and Rowhammer attacks as the most practically relevant out-of-model attacks for this scheme.

### Cited Findings
- `README.md:367-368`: "Side channels, beyond the source. The constant-time theorems are about the Rust source: the compiler, the processor's instruction timing, speculation, power and faults are outside them."
- `README.md:371`: "Faults. Nothing is proved about a disturbed computation."
- `README.md:356-357`: "External DER parsing, operating-system entropy, allocation, and physical memory wiping have separate trust assumptions."
- `README.md:370`: "Wiping (FIPS 205 §3.1): done by `compat/` and tested there, not proved."
- `lean/CT_STATUS.md:488`: "Faults. Nothing is claimed about a disturbed computation."; `lean/CT_STATUS.md:179` and `349` list faults among what the constant-time statements do not cover.
- `HANDOFF.md:58-61`: "Removed on 2026-11-22: the fault-check signer ... Removed on 2026-11-22 at the owner's request (the fault-tolerance feature is not needed). It exists, with everything below, up to git commit `01580f6`." The list of removed items (`61-87`) includes the Rust functions `sign_checked`, `sign_deterministic_checked`, `slh_sign_checked`, `slh_sign_internal_checked`, `ht_sign_checked`, `fors_pk_gen`; `SigningKey::try_sign_checked` in `compat`; Lean specification, refinement, constant-time and security theorems about them; and `ct-evidence` entries. The removing commit is `55b2cb4` "Remove the fault-check signer; verify hardware SHA-512; move the adapter's decisions into the verified crate" (`git log --grep=fault`).
- README at `01580f6` (lines 199-203): "Optional guard against faults. `try_sign_checked` computes each value that a one-time key ... detects the published fault attack on this family. RustCrypto's crate and OpenSSL do not do this, and the default signing methods do not either. What is proved about it is listed above; that it detects faults is an argument, not a theorem."
- `rust/src/` and `rust/tests/` contain no occurrence of the word "fault" (case-insensitive grep; the only hits were `default`).
- `reports/Trusted statements review.md`, `reports/Post-quantum security claim.md`, `security/STATUS.md`, `RELEASE.md`, `compat/README.md`: a case-insensitive search for "fault" / "disturb" returned only "default" and one unrelated "illegal-instruction fault" (`reports/Trusted statements review.md:93`). No fault-resistance claim and no explicit fault disclaimer was found in those files. `security/STATUS.md:215` and `431` list side channels as outside the security statements.
- `research_notes/Constant time proofs for SLH DSA/slhdsa_secrecy.md`:
  - line 166: in the hedged variant R is fresh per signature; "in the deterministic variant the same (key, M) always yields the same path, which is what makes fault attacks easier (question 4) but still does not create a timing leak of the key."
  - line 178: "Every published key-recovery or forgery attack is either power/EM analysis of the PRF (and F) calls that consume SK.seed, or a fault attack (glitching or Rowhammer) that makes a WOTS+ key sign two different values. A cryptographic-constant-time proof addresses none of these".
  - lines 197-205 (class (c), fault injection): cites Castelnovi-Martinelli-Prest "Grafting Trees" (ePrint 2018/102), Genêt et al. "Practical Fault Injection Attacks on SPHINCS" (2018/674), Amiet et al. "Mind the Glitch" (citation only), Genêt "On Protecting SPHINCS+ Against Fault Attacks" (TCHES 2023, "recommends real-world deployments of SPHINCS+ to implement redundancy checks"; caching countermeasures circumvented), a 2026 TCHES countermeasures paper (unverified beyond the listing), SP 800-208's sign-each-root-once requirement, and the SPHINCS+ specification's remark that the secret key holds PK.root "possibly ... for fault attack mitigation"; conclusion "Relevance of a constant-time proof: none."
  - lines 207-210 (class (d), Rowhammer): SLasH-DSA (arXiv 2509.13048) against OpenSSL 3.5.1, universal forgery for SHAKE-128f deterministic, SHA2-128s and SHAKE-192f randomized; "this is the most practically relevant out-of-model attack for the parameter set of interest."
  - lines 213-214: model boundary excludes "power/EM (b), faults (c, d), transient-execution leaks, or memory disclosure"; "Deterministic signing is strictly worse for (b), (c) and (d), because the same computation can be repeated".
- `research_notes/Constant time proofs for SLH DSA/limits_and_wording.md`:
  - line 179: "fault/Rowhammer attacks on SPHINCS+/SLH-DSA signing are a published, practical concern — so a constant-time theorem should say plainly that it is not a fault-resistance or zeroisation claim."
  - line 182: quotes FIPS 205 §3.2 "Care must be taken to protect implementations against attacks, such as side-channel attacks or fault attacks".
  - line 184: FIPS 205 §9.2, hedged is the default and "should be used on platforms where side-channel attacks are a concern".
  - line 186: s2n-bignum's wording that physical faults and fault injection "are entirely out of scope".
  - line 198: "For SLH-DSA the fault item deserves more than boilerplate: a single faulted signature can enable forgery in the SPHINCS framework ... Saying whether the implementation defaults to hedged signing (FIPS 205 §9.2) is relevant context but is not a fault countermeasure claim."
  - line 280: suggested out-of-scope sentence listing "fault injection and Rowhammer".

### Inferences
- Current public position: faults are explicitly out of scope in two places (README, CT status) and absent from the security reports; no document claims fault resistance, so adding a countermeasure would be a new claim that needs its own wording ("an argument, not a theorem" was the earlier formulation).
- The cache module's own documentation describes its contents as public and safe to share (`rust/src/cache.rs:60-62`) and says nothing about integrity; given section 2, integrity of the layer-d-2 root slots matters even though confidentiality does not.
- The earlier notes' observation that deterministic signing is the more exposed mode lines up with the FORS / low-layer analysis in section 2; for the top layers the mode makes little difference because those one-time keys are reused across almost all signatures regardless.

### Gaps
- `reports/Trusted statements review.md` and `reports/Post-quantum security claim.md` were searched by keyword only, not read in full.
- `compat/README.md` and `RELEASE.md` were searched by keyword only.
- I did not check whether the published 0.2.0 release notes mention the removal of the checked signer.
