import HarnessX86.PLoad
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem trim2 (m : Memory) (a : Nat) : m.readLE a 2%65536=m.readLE a 2 :=
  Nat.mod_eq_of_lt (readLE_lt _ _ _)
theorem low2 (m : Memory) (a : Nat) : m.readLE a 2%4294967296=m.readLE a 2 := by
  have : m.readLE a 2<65536 := readLE_lt _ _ _
  omega

def start16 (m : Memory) (z : Batch) (j : Nat) :=
  let b := rawBlock m z j
  let t := m
  let t := t.writeLE (z.sp+128) 16 (pack4 (b.get 0 16))
  let t := t.writeLE (z.sp+56) 4 (b.get 16 2)
  let t := t.writeLE (z.sp+112) 16 (pack4 (b.get 40 16))
  let t := t.writeLE (z.sp+60) 4 (revBytesNat 4 (b.get 56 4))
  let t := t.writeLE (z.sp+64) 4 (revBytesNat 4 (b.get 60 4))
  t


def start24 (m : Memory) (z : Batch) (j : Nat) :=
  let b := rawBlock m z j
  let t := m
  let t := t.writeLE (z.sp+88) 8 (j)
  let t := t.writeLE (z.sp+80) 8 (z.atBlock j)
  let t := t.writeLE (z.sp+112) 16 (pack4 (b.get 0 16))
  let t := t.writeLE (z.sp+44) 4 (b.get 16 2)
  let t := t.writeLE (z.sp+96) 16 (pack4 (b.get 48 16))
  t


def start32 (m : Memory) (z : Batch) (j : Nat) :=
  let b := rawBlock m z j
  let t := m
  let t := t.writeLE (z.sp+96) 8 (z.atBlock j)
  let t := t.writeLE (z.sp+112) 16 (pack4 (b.get 0 16))
  let t := t.writeLE (z.sp+48) 4 (b.get 16 2)
  let t := t.writeLE (z.sp+60) 4 (revBytesNat 4 (b.get 56 4))
  let t := t.writeLE (z.sp+8) 4 (revBytesNat 4 (b.get 60 4))
  t

theorem launch16 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x20a5b6#64) (q : picked16 z s j start stop)
    (al : z.sp%16=0) (hi : z.sp+664≤2^47)
    (hw : s.mem.accessible z.sp 664 true) (hd : z.atBlock j+64≤2^47)
    (_ne : z.sp+664≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (hr : s.mem.accessible (z.atBlock j) 64 false)
    (_hj : j<128) (hs : start<2^32) :
    ReachesRet image 0x20a640 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 8=BitVec.ofNat 64 start ∧
      stable [12,13,14,15] s t ∧ t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      carried16 t (rawBlock s.mem z j) (payload (rawBlock s.mem z j)) ∧
      t.mem=start16 s.mem z j := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14⟩ := q
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x20a640]
  refine ⟨bv64 _ _ (Nat.mod_eq_of_lt hs),by simp [stable,setRegF],?_,?_⟩
  · unfold carried16
    rw [rear_start _ _ (by decide)]
    exact ⟨p7,p8,p9,p10⟩
  · have low : s.mem.readLE z.sp 2=s.mem.readLE (z.atBlock j+16) 2 := by
      rw [← get_low_half,p4,get_low_half]
    simp only [low,trim2,low2,small4,reverse4]
    rfl


theorem launch24 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x2109b3#64) (q : picked24 z s j start stop)
    (al : z.sp%16=0) (hi : z.sp+648≤2^47)
    (hw : s.mem.accessible z.sp 648 true) (hd : z.atBlock j+64≤2^47)
    (ne : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (hr : s.mem.accessible (z.atBlock j) 64 false)
    (hj : j<128) (_hs : start<2^32) :
    ReachesRet image 0x210a30 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 13=BitVec.ofNat 64 start ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      carried24 t (rawBlock s.mem z j) (payload (rawBlock s.mem z j)) ∧
      t.mem=start24 s.mem z j := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13⟩ := q
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x210a30]
  refine ⟨?_,?_⟩
  · unfold carried24
    rw [rear_start _ _ (by decide)]
    exact ⟨rfl,p10,p11⟩
  simp only [get_low_half,low2]
  rfl


theorem launch32 (s : State) (z : Batch) (j start stop : Nat)
    (pc : s.rip=0x21713b#64) (q : picked32 z s j start stop)
    (al : z.sp%16=0) (hi : z.sp+648≤2^47)
    (hw : s.mem.accessible z.sp 648 true) (hd : z.atBlock j+64≤2^47)
    (ne : z.sp+648≤z.atBlock j ∨ z.atBlock j+64≤z.sp-8)
    (hr : s.mem.accessible (z.atBlock j) 64 false)
    (_hj : j<128) (_hs : start<2^32) :
    ReachesRet image 0x2171a0 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.regs 14=BitVec.ofNat 64 start ∧
      t.regs 0=BitVec.ofNat 64 (s.mem.readLE (z.atBlock j+22) 2) ∧
      carried32 t (rawBlock s.mem z j) (payload (rawBlock s.mem z j)) ∧
      t.mem=start32 s.mem z j := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16⟩ := q
  have align : ∀ k : Nat, (z.sp+k)%16=k%16 := by
    intro k;rw [Nat.add_mod,al,Nat.zero_add,Nat.mod_mod]
  janus64_run [align,al] until [0x2171a0]
  refine ⟨?_,?_⟩
  · unfold carried32
    rw [rear_start _ _ (by decide)]
    exact ⟨rfl,p10,p11,p12,p13⟩
  simp only [get_low_half,low2,small4,reverse4]
  rfl

end Sha.Portable
end HarnessX86.Process
