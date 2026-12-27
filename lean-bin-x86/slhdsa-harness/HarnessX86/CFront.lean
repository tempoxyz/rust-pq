import HarnessX86.CChain
import HarnessX86.WLaunch
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

abbrev C.clearReg (r : C) := if r.n=32 then 12 else 14
abbrev C.wlen (r : C) := 2*r.n+3

def Row (r : C) (z : Args) (s : State) (i : Nat) :=
  s.regs 4 = BitVec.ofNat 64 z.sp ∧ s.regs r.ar = BitVec.ofNat 64 (z.sp+r.aa) ∧
  s.regs 15 = BitVec.ofNat 64 z.tree ∧ s.regs r.tag = BitVec.ofNat 64 i ∧
  s.regs r.layerReg = BitVec.ofNat 64 z.layer ∧ (r.n=16 → s.regs 13 = BitVec.ofNat 64 z.kp)

def Front (r : C) (goPc : Nat) : Prop :=
  ∀ (s : State) (z : Args) (i len : Nat), s.rip = BitVec.ofNat 64 r.row → Row r z s i →
    s.regs 6 = BitVec.ofNat 64 len → i < 256 → len < 2^47 →
    z.sp+r.v.save ≤ 2^47 → s.mem.accessible z.sp r.v.save true →
    ReachesRet image (BitVec.ofNat 64 goPc) s fun t =>
      Row r z t i ∧ t.regs 3 = s.regs 3 ∧ t.regs r.clearReg = 0 ∧
      t.regs 0 = BitVec.ofNat 64 i ∧ t.mem=s.mem.writeLE (z.sp+r.v.chain.lk) 8 len

macro "sc_front " v:term " to " goPc:num bad:num : tactic => `(tactic| (
  rintro s z i len pc ⟨h4,ha,ht,hi,hl,hk⟩ h6 ib ln up wr
  simp [$v:term] at ha hi hl hk up wr
  janus64_run until [$goPc,$bad]
  all_goals try refine ReachesRet.done rfl ?_
  all_goals
    have zero : (BitVec.ofNat 64 i >>> 32).toNat=0 := by
      simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat];omega
    rename_i hbr
    rw [ite_eq_left zero] at hbr
    try bv_omega
  all_goals simp [Row,C.clearReg,setRegF,h4,ha,ht,hi,hl,hk,Nat.mod_eq_of_lt (by omega : len<18446744073709551616)]
  all_goals simp only [Nat.shiftRight_eq_div_pow,Nat.reducePow,Nat.mod_eq_of_lt (by omega : i<18446744073709551616),Nat.div_eq_of_lt (by omega : i<4294967296),ite_true,true_and]
  all_goals bv_omega))

theorem head16 : Front c16 0x2199c4 := by sc_front c16 to 0x2199c4 0x21a30d
theorem head24 : Front c24 0x21d48b := by sc_front c24 to 0x21d48b 0x21deda
theorem head32 : Front c32 0x220dad := by sc_front c32 to 0x220dad 0x22181c

end SignChain
end HarnessX86.Process
