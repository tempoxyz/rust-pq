import HarnessX86.FClone
import HarnessX86.FAddress
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

open Recovery (CopyBlock)

abbrev wire (c : ByteLoop) (reg offset dst n : Nat) : ByteLoop :=
  ⟨c.head,c.latch,c.done,15,reg,offset,dst,n⟩

structure Wire (c : ByteLoop) (reg offset dst n : Nat) : Prop where
  body : Body (wire c reg offset dst n)
  latch : Latch (wire c reg offset dst n)

theorem Wire.feed {c : ByteLoop} {reg offset dst n : Nat} (b : Wire c reg offset dst n)
    (hreg : reg=4 ∨ reg=13) (hn : 0 < n) (pc : s.rip = BitVec.ofNat 64 c.head)
    (w : s.regs 4 = BitVec.ofNat 64 sp) (src : s.regs reg = BitVec.ofNat 64 a)
    (i : s.regs 15 = 0) (p : s.regs 0 = BitVec.ofNat 64 pos)
    (hp : pos+n < 136) (hi : sp+dst+208 ≤ 2^47) (ha : a+offset+n ≤ 2^47)
    (sep : sp+dst+208 ≤ a+offset ∨ a+offset+n ≤ sp+dst)
    (hw : s.mem.accessible (sp+dst) 208 true) (hr : s.mem.accessible (a+offset) n false)
    (hm : s.mem.readLE (sp+dst+200) 8 = pos) :
    ReachesRet image (BitVec.ofNat 64 c.done) s fun t =>
      Stream.Keep 15 s t ∧ t.regs 0 = BitVec.ofNat 64 (pos+n) ∧
      MemFrame s.mem t.mem [(sp+dst,sp+dst+208)] ∧ t.mem.readLE (sp+dst+200) 8 = pos+n ∧
      sponge t.mem (sp+dst) = (outBytes s.mem (a+offset) n).foldl Spec.Keccak.feed (sponge s.mem (sp+dst)) := by
  refine (shortLoop _ b.body b.latch (by change 15≠4;decide) (by change 3≤reg;omega)
    (by change reg≠15;omega) hn s sp a pos pc w src i p hp hi ha sep hw hr hm).mono ?_
  rintro t ⟨t0,_,kt,fs,ml,fr⟩
  exact ⟨Stream.keepOfHeld kt,t0,fs,ml,fr⟩

structure Engine (f : F) (l : Lane) : Prop where
  layout : Layout f
  first : l.first < 2^47
  second : l.second < 2^47
  src : l.src = f.x ∨ l.src = f.y
  dst : l.dst = f.x ∨ l.dst = f.y
  one : Wire l.one 13 0 f.aa f.n
  ser : Serialize f l
  two : Wire l.two 4 f.bb f.aa 32
  ab : CopyBlock l.two.done l.first f.br f.ar f.bb f.aa
  a : Again f l
  three : Wire l.three 4 l.src f.bb f.n
  b : Next l
  four : Wire l.four 4 l.dst f.bb f.n
  ba : CopyBlock l.four.done l.second f.ar f.br f.aa f.bb

theorem enginef16L : Engine f16 f16L :=
  ⟨layout16,by decide,by decide,by decide,by decide,
    ⟨f16_1_body,f16_1_latch⟩,serf16L,⟨f16_3_body,f16_3_latch⟩,caf16L,againf16L,
    ⟨f16_5_body,f16_5_latch⟩,nextf16L,⟨f16_7_body,f16_7_latch⟩,cbf16L⟩
theorem enginef16R : Engine f16 f16R :=
  ⟨layout16,by decide,by decide,by decide,by decide,
    ⟨f16_2_body,f16_2_latch⟩,serf16R,⟨f16_4_body,f16_4_latch⟩,caf16R,againf16R,
    ⟨f16_6_body,f16_6_latch⟩,nextf16R,⟨f16_8_body,f16_8_latch⟩,cbf16R⟩
theorem enginef24L : Engine f24 f24L :=
  ⟨layout24,by decide,by decide,by decide,by decide,
    ⟨f24_1_body,f24_1_latch⟩,serf24L,⟨f24_3_body,f24_3_latch⟩,caf24L,againf24L,
    ⟨f24_5_body,f24_5_latch⟩,nextf24L,⟨f24_7_body,f24_7_latch⟩,cbf24L⟩
theorem enginef24R : Engine f24 f24R :=
  ⟨layout24,by decide,by decide,by decide,by decide,
    ⟨f24_2_body,f24_2_latch⟩,serf24R,⟨f24_4_body,f24_4_latch⟩,caf24R,againf24R,
    ⟨f24_6_body,f24_6_latch⟩,nextf24R,⟨f24_8_body,f24_8_latch⟩,cbf24R⟩
theorem enginef32L : Engine f32 f32L :=
  ⟨layout32,by decide,by decide,by decide,by decide,
    ⟨f32_1_body,f32_1_latch⟩,serf32L,⟨f32_3_body,f32_3_latch⟩,caf32L,againf32L,
    ⟨f32_5_body,f32_5_latch⟩,nextf32L,⟨f32_7_body,f32_7_latch⟩,cbf32L⟩
theorem enginef32R : Engine f32 f32R :=
  ⟨layout32,by decide,by decide,by decide,by decide,
    ⟨f32_2_body,f32_2_latch⟩,serf32R,⟨f32_4_body,f32_4_latch⟩,caf32R,againf32R,
    ⟨f32_6_body,f32_6_latch⟩,nextf32R,⟨f32_8_body,f32_8_latch⟩,cbf32R⟩

theorem clone {pc ret dr sr dst src : Nat} (c : CopyBlock pc ret dr sr dst src)
    (e : Space f z s.mem) (hp : s.rip = BitVec.ofNat 64 pc)
    (h4 : s.regs 4 = BitVec.ofNat 64 z.sp)
    (hd : s.regs dr = BitVec.ofNat 64 (z.sp+dst)) (hs : s.regs sr = BitVec.ofNat 64 (z.sp+src))
    (hr : ret < 2^47) (dt : dst+208 ≤ f.frame) (st : src+208 ≤ f.frame)
    (sep : dst+208 ≤ src ∨ src+208 ≤ dst) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem [(z.sp-8,z.sp),(z.sp+dst,z.sp+dst+208)] ∧
      sponge t.mem (z.sp+dst) = sponge s.mem (z.sp+src) := by
  have lo := e.lo
  have hi := e.hi
  refine chain (c s z.sp hp h4 hd hs (by omega) (by omega)
    (e.wr (by omega) (by omega)) e.const.copy) ?_
  rintro t tp ⟨t4,t7,t6,t2,st,mt⟩
  refine (copy_call s t z.sp (z.sp+dst) (z.sp+src) ret tp t4 t7 t6 t2 mt (by omega) (by omega) hr
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,su,fu,eu⟩
  exact ⟨Stream.keepOfSaved (st.trans su) (u4.trans h4.symm),fu,eu⟩

end Forest
end HarnessX86.Process
