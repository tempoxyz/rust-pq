import HarnessX86.IEnter
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.SmallPair
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Portable (Span)
open Spec.SHA256 (Word schedule compress)
variable {pk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j l r ct q : Nat}
  {x y b : Span} {v : List Word}
variable {z : Args}

theorem pad_last (x : Nat) (h : x<65536) :
    x ||| 8388608 = x+65536*128 := by
  rw [Nat.or_comm, show 8388608=(128:Nat) <<< 16 by decide,
    ← Nat.shiftLeft_add_eq_or_of_lt (i:=16) h,Nat.shiftLeft_eq];omega

theorem encode (s : State) (sp ct : Nat) (x y : Span) (w : Nat)
    (pc : s.rip=0x20b1bb#64) (hr : Carried s sp ct x y)
    (h3 : s.regs 3=BitVec.ofNat 64 w) (bw : w<2^64)
    (hw : s.mem.readLE (sp+20) 4=w/16777216%4294967296)
    (hi : sp+360≤2^47) (wr : s.mem.accessible sp 360 true) :
    ReachesRet image 0x20b260 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp+128) ∧ t.regs 6=BitVec.ofNat 64 ct ∧
      t.regs 0=16#64 ∧ t.mem=swaps s.mem (sp+48) (headAt s.mem sp) x y := by
  obtain ⟨h4,h6,h5,h11,h9,h2,h10,h7,h1,h8,v⟩ := hr
  janus64_run until [0x20b260]
  have bu : blend x y<4294967296 := blend_lt _ _
  have rot : (BitVec.ofNat 64 w >>> 24).toNat=w/16777216 := by
    rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bw,Nat.shiftRight_eq_div_pow]
  have hy := y.bound2 14
  have pad : (BitVec.setWidth 32 (BitVec.ofNat 64 (y.get 14 2)) ||| 8388608#32).toNat%4294967296=ending y := by
    rw [Seed.trim32]
    simp only [BitVec.toNat_or,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show y.get 14 2<2^64 by omega),Nat.mod_eq_of_lt (show y.get 14 2<2^32 by omega)]
    exact pad_last _ hy
  simp only [Thash.trim_4,Portable.trimGet,Nat.mod_eq_of_lt bu,reverse4,rot,pad]
  rw [← hw]
  rfl

end Sha.SmallPair
end HarnessX86.Process
