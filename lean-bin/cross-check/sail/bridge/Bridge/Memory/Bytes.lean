import Bridge.Memory.Ram
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {m : RpqBinary.Mem} {D : Bytes} {a : W64} {st : St}

theorem byte1 (c : Coherent m st.mem D) (w : Window D a 1) :
    emulator_read_mem 64 a 1 st = .ok (m a) st := by
  have h := c.get w 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h
  simp only [emulator_read_mem, PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h]

theorem byte4 (c : Coherent m st.mem D) (w : Window D a 4) :
    emulator_read_mem 64 a 4 st = .ok (read32 m a) st := by
  have h := c.get w 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h
  simp only [emulator_read_mem, PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h, Nat.add_assoc, Nat.reduceAdd,
    c.get w 1 (by decide), c.get w 2 (by decide), c.get w 3 (by decide)]
  rfl

private theorem join8 (x : W32) (b c d e : BitVec 8) :
    x ++ (b ++ c ++ d ++ e) = x ++ b ++ c ++ d ++ e := by
  rw [BitVec.append_assoc', BitVec.append_assoc', BitVec.append_assoc']
  rfl

theorem byte8 (c : Coherent m st.mem D) (w : Window D a 8) :
    emulator_read_mem 64 a 8 st = .ok (read64 m a) st := by
  have h := c.get w 0 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] at h
  simp only [emulator_read_mem, PreSail.readBytes, PreSail.readByte, bind, EStateM.bind, get,
    getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, h, Nat.add_assoc, Nat.reduceAdd,
    c.get w 1 (by decide), c.get w 2 (by decide), c.get w 3 (by decide), c.get w 4 (by decide),
    c.get w 5 (by decide), c.get w 6 (by decide), c.get w 7 (by decide)]
  simp only [read64, read32, BitVec.add_assoc, BitVec.reduceAdd, join8]
  rfl

theorem out1 (a : W64) (b : BitVec 8) (st : St) :
    emulator_write_mem 64 a 1 b st = .ok true {st with mem := st.mem.insert a.toNat b} := by
  change (.ok true {st with mem := st.mem.insert a.toNat (b.extractLsb' 0 8)} :
    EStateM.Result (Sail.Error exception) St Bool) = _
  rw [BitVec.extractLsb'_eq_self]

theorem out4 (a : W64) (b : W32) (st : St) :
    emulator_write_mem 64 a 4 b st = .ok true {st with mem := put4 st.mem a.toNat b} := by
  rfl

theorem out8 (a : W64) (b : W64) (st : St) :
    emulator_write_mem 64 a 8 b st = .ok true {st with mem := put8 st.mem a.toNat b} := by
  have lo (i : Nat) (hi : i + 8 ≤ 32) :
      (b.extractLsb' 0 32).extractLsb' i 8 = b.extractLsb' i 8 :=
    BitVec.extractLsb'_extractLsb'_of_le hi
  have hi (i : Nat) (hi : i + 8 ≤ 32) :
      (b.extractLsb' 32 32).extractLsb' i 8 = b.extractLsb' (32 + i) 8 := by
    ext j hj
    simp [show i + j < 32 by omega, Nat.add_assoc]
  simp only [put8, put4, lo 0 (by decide), lo 8 (by decide), lo 16 (by decide), lo 24 (by decide),
    hi 0 (by decide), hi 8 (by decide), hi 16 (by decide), hi 24 (by decide)]
  rfl

end Bridge.Mem
