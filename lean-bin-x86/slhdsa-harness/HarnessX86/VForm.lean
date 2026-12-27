import HarnessX86.VHypertree
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

abbrev V.dp (v : V) := v.hp-8

def V.fargs (v : V) (p : Spec.Params) (sp ptr T L : Nat) : Forest.Args :=
  ⟨sp-32-v.f.frame,sp+v.node,p.a,p.k,v.fs,p.forsSigBytes,ptr,p.mdBytes,seed,sp+v.ad,0,T,L⟩

def descriptor (m : Memory) (a T L : Nat) :=
  (((m.writeLE (a+8) 8 0x300000000).writeLE a 8 T).writeLE (a+16) 4 L).writeLE (a+20) 8 0

def forestArgs (v : V) (m : Memory) (sp n md T L : Nat) :=
  let m := (descriptor m (sp+v.ad) T L).writeLE (sp+v.span) 8 n
  let m := ((m.writeLE (sp-16) 8 (sp+v.ad)).writeLE (sp-24) 8 seed).writeLE (sp-32) 8 md
  m.writeLE (sp-40) 8 v.ft

def mdSize (v : V) (s : State) (sp k : Nat) :=
  if v.n=32 then s.mem.readLE (sp+104) 8 = k else s.regs 12 = BitVec.ofNat 64 k

structure ParamsOnStack (v : V) (s : State) (sp hp k d total : Nat) : Prop where
  height : s.mem.readLE (sp+v.hp) 8 = hp
  trees : s.mem.readLE (sp+v.ka) 8 = k
  levels : s.mem.readLE (sp+v.dl) 8 = d
  len : s.mem.readLE (sp+v.sl) 8 = total

def ready (v : V) (s : State) (w fs T L : Nat) : Prop :=
  s.regs v.xr = BitVec.ofNat 64 w ∧ s.regs 15 = BitVec.ofNat 64 fs ∧
  s.regs 5 = BitVec.ofNat 64 T ∧ s.regs v.lr = BitVec.ofNat 64 L <<< 32

theorem high32 (L : Nat) (h : L < 2^32) :
    BitVec.ofNat 64 L <<< 32 >>> 32 = BitVec.ofNat 64 L := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  omega

theorem saveSize (m : Memory) (a n b : Nat) (h : b % 18446744073709551616 = n) :
    m.writeLE a 8 b = m.writeLE a 8 n := by
  rw [← h,writeLE_mod]

def Form (v : V) : Prop :=
  ∀ (s : State) (sp ptr fs w a k md n T L : Nat), s.rip = BitVec.ofNat 64 v.form →
    s.regs 4 = BitVec.ofNat 64 sp → ready v s w fs T L → s.regs v.ar = BitVec.ofNat 64 a →
    mdSize v s sp md → s.mem.readLE (sp+v.ka) 8 = k → s.mem.readLE (sp+v.dp) 8 = ptr →
    s.mem.readLE (sp+v.sl) 8 = v.n+fs+n → v.n+fs+n < 50000 → a ≤ 14 → k ≤ 35 →
    md ≤ 64 → T < 2^64 → L < 2^32 → 40 ≤ sp → sp+v.frame ≤ 2^47 →
    s.mem.accessible (sp-40) (40+v.frame) true →
    ReachesRet image (BitVec.ofNat 64 v.f.pc) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-40) ∧ t.regs 7 = BitVec.ofNat 64 (sp+v.node) ∧
      t.regs 6 = BitVec.ofNat 64 a ∧ t.regs 2 = BitVec.ofNat 64 k ∧
      t.regs 1 = BitVec.ofNat 64 v.fs ∧ t.regs 8 = BitVec.ofNat 64 fs ∧
      t.regs 9 = BitVec.ofNat 64 ptr ∧ given v t w fs T L ∧ t.mem = forestArgs v s.mem sp n md T L

macro "v_form " a:term : tactic => `(tactic| (
  rintro s sp ptr fs w height k md n T L pc h4 ⟨hw,hs,ht,hl⟩ ha hm hk hp hlen b ba bk bm bt bl lo top wr
  simp [mdSize,$a:term,V.frame,V.dp] at hw hl ha hm hk hp hlen b top wr
  have e := high32 L bl
  have wrap : ∀ (m : Memory) (a : Nat), m.writeLE a 8 (2^64-($a).n-fs+(($a).n+(fs+n))) = m.writeLE a 8 n := by
    intro m a;apply saveSize;simp [$a:term];omega
  simp only [$a:term,Nat.reducePow,Nat.reduceSub] at wrap
  janus64_run [e]
  all_goals
    simp [given,forestArgs,descriptor,$a:term,seed,inputBase,V.fs,V.signature,setRegF,ht,hw,hs,Nat.mod_eq_of_lt (show L < 4294967296 from bl),wrap,Nat.add_assoc]
    repeat' apply And.intro
    all_goals bv_omega))

theorem form16 : Form v16 := by v_form v16
theorem form24 : Form v24 := by v_form v24
theorem form32 : Form v32 := by v_form v32

end Verify
end HarnessX86.Process
