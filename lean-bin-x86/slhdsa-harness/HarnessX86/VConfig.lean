import HarnessX86.RLatch
import HarnessX86.FRecover
import HarnessX86.HMsg
import HarnessX86.WithContext
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify

/-- Register assignments, PCs and local slots of slh_verify_with.
All three procedures use the same convention at their four call sites. -/
structure V where
  r : Recovery.R
  f : Forest.F
  h : HMsg.H
  n : Nat
  pc : Nat
  ep : Nat
  ct : Nat
  hm : Nat
  decode : Nat
  leaf : Nat
  form : Nat
  ft : Nat
  loop : Nat
  back : Nat
  advance : Nat
  test : Nat
  co : Nat
  ho : Nat
  ad : Nat
  node : Nat
  root : Nat
  tmp : Nat
  hp : Nat
  ka : Nat
  sl : Nat
  dl : Nat
  mask : Nat
  span : Nat
  pr : Nat
  ar : Nat
  xr : Nat
  lr : Nat
  ir : Nat
  sr : Nat
  save : Nat

abbrev v16 : V :=
  ⟨Recovery.v16,Forest.f16,HMsg.h16,16,0x224250,0x2242a0,0x2242dc,0x224339,0x224434,0x224513,0x224557,0x2245d0,0x2245f0,0x224634,0x224645,0x22466b,136,160,104,48,64,184,16,24,32,40,88,96,5,14,13,3,15,12,200⟩
abbrev v24 : V :=
  ⟨Recovery.v24,Forest.f24,HMsg.h24,24,0x2246b0,0x224700,0x22473c,0x22488b,0x224984,0x224a63,0x224aa2,0x224b2a,0x224b50,0x224b94,0x224bb2,0x224be0,160,184,128,32,8,208,72,80,88,96,112,120,3,14,13,3,15,12,232⟩
abbrev v32 : V :=
  ⟨Recovery.v32,Forest.f32,HMsg.h32,32,0x224d70,0x224dc1,0x224dfd,0x224fa4,0x2250a4,0x225183,0x2251c5,0x225256,0x225280,0x2252c8,0x2252e6,0x225314,168,192,136,32,0,216,72,80,88,96,120,128,12,13,3,12,13,15,248⟩

abbrev V.frame (v : V) := v.save+56
abbrev V.shift (v : V) := v.mask-8
abbrev seed : Nat := inputBase+2
abbrev V.signature (v : V) := seed+2*v.n
abbrev V.fs (v : V) := v.signature+v.n
abbrev V.ht (v : V) (p : Spec.Params) := v.fs+p.forsSigBytes
abbrev V.total (_ : V) (p : Spec.Params) := p.d*p.xmssSigBytes
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

structure Layout (v : V) : Prop where
  size : 0 < v.n ∧ v.n ≤ 32
  width : v.r.n = v.n
  n : v.f.n = v.n
  len : v.h.n = v.n
  room : v.r.frame ≤ 896 ∧ v.f.frame ≤ 960
  aligned : v.r.frame % 16 = 0 ∧ v.f.frame % 16 = 0
  after : v.back < 2^47 ∧ v.ft < 2^47 ∧ v.ct < 2^47 ∧ v.hm < 2^47
  buf : v.node+v.n ≤ v.tmp ∧ v.tmp+v.n ≤ v.save
  target : v.root+v.n ≤ v.save
  sizeSP : v.frame ≤ 320 ∧ v.frame%16 = 0

theorem layout16 : Layout v16 := by constructor <;> decide
theorem layout24 : Layout v24 := by constructor <;> decide
theorem layout32 : Layout v32 := by constructor <;> decide

structure Profile (v : V) (p : Spec.Params) : Prop where
  family : p.family = .shake
  width : p.n = v.n
  valid : p.Valid
  lg : p.len1 = 2*p.n ∧ p.len2 = 3
  form : p.sigBytes = v.n + p.forsSigBytes + v.total p
  bound : p.sigBytes < 50000
  hg : p.h / p.d = p.hp
  hv : p.h ≤ 68
  digest : 0 < p.m ∧ p.m ≤ 64
  pos : Forest.endPos v.f p.k < 128 ∧ Forest.endPos v.f p.k % 8 = 0
  ht : p.hp = 3 ∨ p.hp = 4 ∨ p.hp = 8 ∨ p.hp = 9
  tree : p.h - p.hp = 54 ∨ p.h - p.hp = 63 ∨ p.h - p.hp = 56 ∨ p.h - p.hp = 64

theorem profile16s : Profile v16 Spec.shake_128s := by
  constructor <;> first | exact Spec.sha2_128s_valid | decide | (constructor <;> decide)
theorem profile16f : Profile v16 Spec.shake_128f := by
  constructor <;> first | exact Spec.sha2_128f_valid | decide | (constructor <;> decide)
theorem profile24s : Profile v24 Spec.shake_192s := by
  constructor <;> first | exact Spec.sha2_192s_valid | decide | (constructor <;> decide)
theorem profile24f : Profile v24 Spec.shake_192f := by
  constructor <;> first | exact Spec.sha2_192f_valid | decide | (constructor <;> decide)
theorem profile32s : Profile v32 Spec.shake_256s := by
  constructor <;> first | exact Spec.sha2_256s_valid | decide | (constructor <;> decide)
theorem profile32f : Profile v32 Spec.shake_256f := by
  constructor <;> first | exact Spec.sha2_256f_valid | decide | (constructor <;> decide)

theorem Profile.recov (e : Profile v p) (l : Layout v) : Recovery.Profile v.r p :=
  ⟨e.family,e.width.trans l.width.symm,e.valid.lgw_eq,e.lg.1,e.lg.2⟩

theorem Profile.len (e : Profile v p) (l : Layout v) : v.r.sigLen p.hp = p.xmssSigBytes := by
  rw [Recovery.R.sigLen,Spec.Params.xmssSigBytes,(e.recov l).size,e.width,l.width]

end Verify
end HarnessX86.Process
