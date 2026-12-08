//! Hash addresses (FIPS 205 §4.2), kept as fields and serialised in the
//! 22-byte compressed form used by the SHA2 parameter sets (§11.2).

pub const WOTS_HASH: u32 = 0;
pub const WOTS_PK: u32 = 1;
pub const TREE: u32 = 2;
pub const FORS_TREE: u32 = 3;
pub const FORS_ROOTS: u32 = 4;
pub const WOTS_PRF: u32 = 5;
pub const FORS_PRF: u32 = 6;

#[derive(Clone, Copy)]
pub struct Adrs {
    /// Layer address.
    pub layer: u32,
    /// Tree address. FIPS 205 allots 12 bytes; every parameter set uses at
    /// most 8, and the compressed form keeps only those 8.
    pub tree: u64,
    /// Address type.
    pub typ: u32,
    /// Word 1: key pair address.
    pub keypair: u32,
    /// Word 2: chain address or tree height.
    pub word2: u32,
    /// Word 3: hash address or tree index.
    pub word3: u32,
}

impl Adrs {
    #[must_use]
    #[allow(
        clippy::new_without_default,
        reason = "a Default instance would not survive scripts/ct-gen.sh, which copies the \
                  translation where `Result` is the leakage-instrumented monad"
    )]
    pub fn new() -> Adrs {
        Adrs { layer: 0, tree: 0, typ: 0, keypair: 0, word2: 0, word3: 0 }
    }

    /// `setTypeAndClear`.
    #[inline]
    #[must_use]
    pub fn with_type(self, typ: u32) -> Adrs {
        Adrs { layer: self.layer, tree: self.tree, typ, keypair: 0, word2: 0, word3: 0 }
    }

    #[inline]
    #[must_use]
    pub fn with_layer(self, layer: u32) -> Adrs {
        Adrs { layer, ..self }
    }

    #[inline]
    #[must_use]
    pub fn with_tree(self, tree: u64) -> Adrs {
        Adrs { tree, ..self }
    }

    #[inline]
    #[must_use]
    pub fn with_keypair(self, keypair: u32) -> Adrs {
        Adrs { keypair, ..self }
    }

    /// `setChainAddress` / `setTreeHeight`.
    #[inline]
    #[must_use]
    pub fn with_word2(self, word2: u32) -> Adrs {
        Adrs { word2, ..self }
    }

    /// `setHashAddress` / `setTreeIndex`.
    #[inline]
    #[must_use]
    pub fn with_word3(self, word3: u32) -> Adrs {
        Adrs { word3, ..self }
    }

    /// The full 32-byte address used by SHAKE, including the zero high word
    /// of the 96-bit tree address.
    #[must_use]
    pub fn full(&self) -> [u8; 32] {
        let layer = self.layer.to_be_bytes();
        let tree = self.tree.to_be_bytes();
        let typ = self.typ.to_be_bytes();
        let kp = self.keypair.to_be_bytes();
        let w2 = self.word2.to_be_bytes();
        let w3 = self.word3.to_be_bytes();
        [
            layer[0], layer[1], layer[2], layer[3],
            0, 0, 0, 0,
            tree[0], tree[1], tree[2], tree[3], tree[4], tree[5], tree[6], tree[7],
            typ[0], typ[1], typ[2], typ[3],
            kp[0], kp[1], kp[2], kp[3],
            w2[0], w2[1], w2[2], w2[3],
            w3[0], w3[1], w3[2], w3[3],
        ]
    }

    /// The compressed address `ADRSc`: layer (1) ‖ tree (8) ‖ type (1) ‖ words (12). The layer
    /// and type keep their low byte only.
    #[inline]
    #[must_use]
    pub fn compress(&self) -> [u8; 22] {
        let layer = self.layer.to_be_bytes();
        let tree = self.tree.to_be_bytes();
        let typ = self.typ.to_be_bytes();
        let kp = self.keypair.to_be_bytes();
        let w2 = self.word2.to_be_bytes();
        let w3 = self.word3.to_be_bytes();
        [
            layer[3],
            tree[0], tree[1], tree[2], tree[3], tree[4], tree[5], tree[6], tree[7],
            typ[3],
            kp[0], kp[1], kp[2], kp[3],
            w2[0], w2[1], w2[2], w2[3],
            w3[0], w3[1], w3[2], w3[3],
        ]
    }
}
