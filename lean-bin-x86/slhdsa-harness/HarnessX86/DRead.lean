import HarnessX86.DFlip32
import HarnessX86.DFlip64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

theorem flip32 (s : State) (sp a i n : Nat) (pc : s.rip=0x20b40e#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 6=BitVec.ofNat 64 a)
    (ix : s.regs 1=BitVec.ofNat 64 i) (sz : s.regs 2=BitVec.ofNat 64 n)
    (hi : i+64≤n) (ha : a+n≤2^47) (hs : sp+72≤2^47)
    (ne : sp+72≤a+i ∨ a+i+64≤sp+8)
    (hw : s.mem.accessible (sp+8) 64 true) (hr : s.mem.accessible (a+i) 64 false) :
    ReachesRet image (0x20b590#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 7=s.regs 7 ∧ t.regs 0=16#64 ∧
      MemFrame s.mem t.mem [(sp+8,sp+72)] ∧
      Bank t.mem (sp+8) (Spec.SHA256.blockWords (outBytes s.mem (a+i) 64)) := by
  refine chain (flip32_0 s sp a i n pc h4
    src ix sz hi ha hs ne
    hw hr) ?_
  rintro t tp ⟨t4,kt,t7,t6,t1,t2,f1⟩
  have ks1 := kt
  refine chain (flip32_1 t sp a i n tp t4
    ((t6).trans src) ((t1).trans ix) ((t2).trans sz) hi ha hs ne
    ((f1.frame.accessible _ _ _).trans hw) ((f1.frame.accessible _ _ _).trans hr)) ?_
  rintro u up ⟨u4,ku,u7,u6,u1,u2,fu⟩
  have f2 := f1.link fu (by decide) (by decide) (by omega)
  have ks2 := ks1.trans ku
  replace u6 := u6.trans t6
  replace u1 := u1.trans t1
  replace u2 := u2.trans t2
  refine chain (flip32_2 u sp a i n up u4
    ((u6).trans src) ((u1).trans ix) ((u2).trans sz) hi ha hs ne
    ((f2.frame.accessible _ _ _).trans hw) ((f2.frame.accessible _ _ _).trans hr)) ?_
  rintro v vp ⟨v4,kv,v7,v6,v1,v2,fv⟩
  have f3 := f2.link fv (by decide) (by decide) (by omega)
  have ks3 := ks2.trans kv
  replace v6 := v6.trans u6
  replace v1 := v1.trans u1
  replace v2 := v2.trans u2
  refine chain (flip32_3 v sp a i n vp v4
    ((v6).trans src) ((v1).trans ix) ((v2).trans sz) hi ha hs ne
    ((f3.frame.accessible _ _ _).trans hw) ((f3.frame.accessible _ _ _).trans hr)) ?_
  rintro z zp ⟨z4,kz,z7,z6,z1,z2,z0,fz⟩
  have f4 := f3.link fz (by decide) (by decide) (by omega)
  have ks4 := ks3.trans kz
  refine ReachesRet.done zp ⟨z4,ks4,z7.trans (v7.trans (u7.trans t7)),z0,?_,f4.bank32⟩
  simpa only [Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] using f4.frame


theorem flip64 (s : State) (sp a i n : Nat) (pc : s.rip=0x211645#64)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (src : s.regs 12=BitVec.ofNat 64 a)
    (ix : s.regs 15=BitVec.ofNat 64 i) (sz : s.regs 13=BitVec.ofNat 64 n)
    (hi : i+128≤n) (ha : a+n≤2^47) (hs : sp+184≤2^47)
    (ne : sp+184≤a+i ∨ a+i+128≤sp+56)
    (hw : s.mem.accessible (sp+56) 128 true) (hr : s.mem.accessible (a+i) 128 false) :
    ReachesRet image (0x211800#64) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ saved s t ∧ t.regs 0=16#64 ∧
      MemFrame s.mem t.mem [(sp+56,sp+184)] ∧
      Bank t.mem (sp+56) (Spec.SHA512.blockWords (outBytes s.mem (a+i) 128)) := by
  refine chain (flip64_0 s sp a i n pc h4
    src ix sz hi ha hs ne
    hw hr) ?_
  rintro t tp ⟨t4,kt,f1⟩
  have ks1 := kt
  refine chain (flip64_1 t sp a i n tp t4
    ((ks1.r12).trans src) ((ks1.r15).trans ix) ((ks1.r13).trans sz) hi ha hs ne
    ((f1.frame.accessible _ _ _).trans hw) ((f1.frame.accessible _ _ _).trans hr)) ?_
  rintro u up ⟨u4,ku,fu⟩
  have f2 := f1.link fu (by decide) (by decide) (by omega)
  have ks2 := ks1.trans ku
  refine chain (flip64_2 u sp a i n up u4
    ((ks2.r12).trans src) ((ks2.r15).trans ix) ((ks2.r13).trans sz) hi ha hs ne
    ((f2.frame.accessible _ _ _).trans hw) ((f2.frame.accessible _ _ _).trans hr)) ?_
  rintro v vp ⟨v4,kv,fv⟩
  have f3 := f2.link fv (by decide) (by decide) (by omega)
  have ks3 := ks2.trans kv
  refine chain (flip64_3 v sp a i n vp v4
    ((ks3.r12).trans src) ((ks3.r15).trans ix) ((ks3.r13).trans sz) hi ha hs ne
    ((f3.frame.accessible _ _ _).trans hw) ((f3.frame.accessible _ _ _).trans hr)) ?_
  rintro z zp ⟨z4,kz,z0,fz⟩
  have f4 := f3.link fz (by decide) (by decide) (by omega)
  have ks4 := ks3.trans kz
  refine ReachesRet.done zp ⟨z4,ks4,z0,?_,f4.bank64⟩
  simpa only [Nat.reduceMul,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero] using f4.frame

end Sha
end HarnessX86.Process
