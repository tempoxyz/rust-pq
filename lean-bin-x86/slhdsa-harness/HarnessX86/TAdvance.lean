import HarnessX86.TConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def cacheLeaf (v : H) (sp x : Nat) (m : Memory) :=
  if v.n=32 then m.writeLE (sp+v.c.leaf) 8 x else m

def Advance (v : H) : Prop :=
  ∀ (s : State) (z : Args) (len d h size out : Nat), s.rip=BitVec.ofNat 64 v.advance →
    reg v s z.sp z.tree (z.layer+1) size → s.regs v.c.ar=BitVec.ofNat 64 (z.sp+v.raw) →
    s.regs v.old=BitVec.ofNat 64 len → z.layer<d → d≤22 → z.tree<2^64 → 0<h → h≤9 →
    z.sp+v.s.save ≤ 2^47 → s.mem.accessible z.sp v.s.save true →
    s.mem.readLE (z.sp+v.mask) 8=2^h-1 → s.mem.readLE (z.sp+v.s.shift) 8=h →
    s.mem.readLE (z.sp+v.depth) 4=d → s.mem.readLE (z.sp+v.s.out) 8=out →
    ReachesRet image (BitVec.ofNat 64 (if z.layer+1=d then v.done else v.c.beginLayer)) s fun t =>
      SignChain.In v.c (next z h) t len ∧ t.regs 3=s.regs 3 ∧ t.regs v.old=BitVec.ofNat 64 len ∧
      (v.n=32 → t.regs 5=BitVec.ofNat 64 out) ∧ t.mem=cacheLeaf v z.sp (z.tree%2^h) s.mem

macro "ht_advance " v:term " to " p:num q:num bad:num : tactic => `(tactic| (
  rintro s z len d h n out pc ⟨h4,ht,hj,hn⟩ ha hl lt high bt pos bh top wr hm sh hd ho
  have small : z.tree%2^h < 2^32 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) bh
    have := Nat.mod_lt z.tree (Nat.two_pow_pos h)
    omega
  have e := Verify.maskSmall h z.tree bh bt
  have clearH : (BitVec.ofNat 64 (z.tree%2^h) >>> 32).toNat = 0 := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.toNat_ofNat];omega
  simp [$v:term,H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,SignChain.C.beginLayer] at hj hn ha hl top wr hm sh hd ho ⊢
  janus64_run [e] until [$p,$q,$bad]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega | bv_omega
    all_goals
      simp [SignChain.In,SignChain.fixedStart,SignChain.C.msg,SignChain.C.leafIn,next,cacheLeaf,
        H.c,H.s,H.r,H.lr,H.pr,H.jr,H.mask,H.raw,H.msg,SignTree.M.q,SignTree.M.n,SignTree.M.v,SignChain.C.msg,setRegF,h4,ha,ht,hj,hn,hl,ho,
        Nat.mod_eq_of_lt (by omega : h < 64),Verify.upTree _ _ bt,
        Nat.mod_eq_of_lt (by omega : z.tree%2^h < 18446744073709551616)]
      repeat' apply And.intro
      all_goals first | bv_omega | (rw [readLE_writeLE_self];omega)))

theorem advance16 : Advance h16 := by ht_advance h16 to 0x21a321 0x219913 0x21a317
theorem advance24 : Advance h24 := by ht_advance h24 to 0x21deee 0x21d3d8 0x21dee4
theorem advance32 : Advance h32 := by ht_advance h32 to 0x221830 0x220cf3 0x221826

end SignHT
end HarnessX86.Process
