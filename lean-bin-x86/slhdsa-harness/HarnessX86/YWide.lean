import HarnessX86.YPair
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

open Spec.SHA512 (Word compress)
variable {v : List Word}

theorem wide24 (s : State) (z : Args) (i h : Nat)
    (pc : s.rip=0x210db4#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : tmp n24 z s i h) (arg : s.mem.readLE (z.sp+272) 4=z.layer)
    (lo : 8≤z.sp) (hi : z.sp+276≤2^47) (bi : i<2^32) (bh : h+1<2^32)
    (bl : z.layer<2^32) (bt : z.tree<2^64)
    (hw : s.mem.accessible (z.sp-8) 284 true) :
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+152) ∧
      t.regs 6=BitVec.ofNat 64 z.seed ∧ t.regs 2=BitVec.ofNat 64 (z.sp+24) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧
      t.mem=(parent24 s.mem z i h).writeLE (z.sp-8) 8 0x210e2c := by
  simp [tmp,n24,Code.size,Thash.u24,Keys.q24,Keys.Variant.n,Portable.b24] at r
  obtain ⟨h5,h15,h3,h12,h13,h14⟩ := r
  janus64_run until [0x211600]
  simp [parent24,zero24,parentBytes,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bh,reverse4]
  all_goals repeat' first | constructor | bv_omega | rfl

theorem flush24 (s : State) (sp d : Nat)
    (pc : s.rip=0x210e2c#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (dst : s.mem.readLE (sp+16) 8=d) (hi : sp+216≤2^47) (hd : d+24≤2^47)
    (hr : s.mem.accessible sp 216 true) (hw : s.mem.accessible d 24 true)
    (bv : Bank s.mem (sp+152) v) (hv : v.length=8) :
    ReachesRet image 0x210e8b s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem [(d,d+24)] ∧
      outBytes t.mem d 24=(Digest.D64.serialize v).take 24 := by
  have raw : ReachesRet image 0x210e8b s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=Thash.emit s.mem d v 3 := by
    obtain ⟨a,b,c,e,f,g,h,j⟩ := W64.bank_eight bv hv
    simp only [Nat.add_assoc,Nat.reduceAdd] at b c e f g h j
    janus64_run until [0x210e8b]
    all_goals rfl
  refine raw.mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt]
  exact ⟨t4,Thash.emit_frame _ _ _ 3,Thash.emit_out _ _ _ 3 (by omega)⟩


theorem wide32 (s : State) (z : Args) (i h : Nat)
    (pc : s.rip=0x217574#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : tmp n32 z s i h) (arg : s.mem.readLE (z.sp+272) 4=z.layer)
    (lo : 8≤z.sp) (hi : z.sp+276≤2^47) (bi : i<2^32) (bh : h+1<2^32)
    (bl : z.layer<2^32) (bt : z.tree<2^64)
    (hw : s.mem.accessible (z.sp-8) 284 true) :
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+152) ∧
      t.regs 6=BitVec.ofNat 64 z.seed ∧ t.regs 2=BitVec.ofNat 64 (z.sp+24) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧
      t.mem=(parent32 s.mem z i h).writeLE (z.sp-8) 8 0x2175e7 := by
  simp [tmp,n32,Code.size,Thash.u32,Keys.q32,Keys.Variant.n,Portable.b32] at r
  obtain ⟨h5,h15,h3,h12,h13,h14⟩ := r
  janus64_run until [0x211600]
  simp [parent32,zero32,parentBytes,Nat.mod_eq_of_lt bi,Nat.mod_eq_of_lt bh,reverse4]
  all_goals repeat' first | constructor | bv_omega | rfl

theorem flush32 (s : State) (sp d : Nat)
    (pc : s.rip=0x2175e7#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (dst : s.mem.readLE (sp+16) 8=d) (hi : sp+216≤2^47) (hd : d+32≤2^47)
    (hr : s.mem.accessible sp 216 true) (hw : s.mem.accessible d 32 true)
    (bv : Bank s.mem (sp+152) v) (hv : v.length=8) :
    ReachesRet image 0x217655 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem [(d,d+32)] ∧
      outBytes t.mem d 32=(Digest.D64.serialize v).take 32 := by
  have raw : ReachesRet image 0x217655 s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=Thash.emit s.mem d v 4 := by
    obtain ⟨a,b,c,e,f,g,h,j⟩ := W64.bank_eight bv hv
    simp only [Nat.add_assoc,Nat.reduceAdd] at b c e f g h j
    janus64_run until [0x217655]
    all_goals rfl
  refine raw.mono ?_
  rintro t ⟨t4,mt⟩
  rw [mt]
  exact ⟨t4,Thash.emit_frame _ _ _ 4,Thash.emit_out _ _ _ 4 (by omega)⟩

end Sha.Tree
end HarnessX86.Process
