import HarnessX86.Nodes
import HarnessX86.AComplete
import HarnessX86.VConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF

/-- The inlined SHAKE signing procedures. Offsets are relative to RSP
after the register saves and local allocation. -/
structure S where
  v : Verify.V
  node : Node.N
  b : BaseB.Site
  secret : Append.Site
  sibling : Append.Site
  chain : Append.Site
  xmss : Append.Site
  n : Nat
  save : Nat
  entry : Nat
  par : Nat
  sk : Nat
  pk : Nat
  r : Nat
  out : Nat
  ho : Nat
  hp : Nat
  shift : Nat
  ad : Nat
  ad2 : Nat
  k : Nat
  a : Nat
  a4 : Nat
  md : Nat
  len : Nat
  kp : Nat
  dp : Nat
  tree : Nat
  leaf : Nat
  zero : Nat
  digit : Nat
  stash : Nat
  hold : Nat
  jr : Nat
  down : Nat
  row : Nat
  idx : Nat
  path : Nat
  start : Nat
  back : Nat
  stop : Nat
  ret : Nat
  ht : Nat

abbrev s16 : S :=
  ⟨Verify.v16,Node.n16,BaseB.sign16,Append.secret16,Append.sibling16,Append.chain16,Append.xmss16,
   16,824,0x219030,120,400,144,48,448,784,96,752,480,512,80,72,28,32,64,88,112,104,136,128,40,160,12,14,13,0x21a15e,0x21a17a,0x21a220,0x21a239,0x21a150,0x21a2f4,0x2196aa,0x2196e7⟩
abbrev s24 : S :=
  ⟨Verify.v24,Node.n24,BaseB.sign24,Append.secret24,Append.sibling24,Append.chain24,Append.xmss24,
   24,888,0x21cab0,80,720,432,768,504,840,72,752,144,512,56,136,128,8,104,88,120,112,96,20,68,24,12,14,12,0x21dcfe,0x21dd1d,0x21ddd0,0x21dde9,0x21dcf0,0x21dec1,0x21d146,0x21d17f⟩
abbrev s32 : S :=
  ⟨Verify.v32,Node.n32,BaseB.sign32,Append.secret32,Append.sibling32,Append.chain32,Append.xmss32,
   32,1016,0x2203b0,112,816,480,880,448,920,40,800,512,144,32,104,12,0,136,24,96,88,128,120,16,208,5,12,14,0x22163e,0x22165a,0x221710,0x221729,0x221630,0x2217fb,0x220a51,0x220a94⟩
abbrev S.frame (v : S) := v.save+56
abbrev S.vec (v : S) := v.secret.d
abbrev S.tmp (v : S) := v.b.d
abbrev S.dest (v : S) := v.secret.src

structure Args where
  sp : Nat
  tree : Nat
  kp : Nat
  a : Nat
  k : Nat
  md : Nat
  ptr : Nat
  origin : Nat
  ds : List Nat
  sk : Bytes
  pk : Bytes

def Args.address (z : Args) : Spec.Adrs := ⟨0,z.tree,Spec.FORS_TREE,z.kp,0,0⟩
def Args.sub (z : Args) (v : S) : Node.Args :=
  ⟨z.sp-v.node.frame,z.sp+v.tmp,z.sp+v.sk,z.sp+v.pk,z.sp+v.ad2,z.tree,z.kp⟩

open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

/-- Separate the private hash and child call workspaces from the signature
header and arena. Only the 192-bit version spills the outer index. -/
def localArea (v : S) (sp : Nat) :=
  [(sp-4096,sp),(sp+v.digit,sp+v.digit+4),(sp+v.stash,sp+v.stash+8),
   (sp+v.tmp,sp+v.tmp+32),(sp+v.dest,sp+v.dest+v.n)]
def area (v : S) (sp origin : Nat) :=
  (sp+v.vec,sp+v.vec+24) :: (Arena.base+origin,cursor+8) :: localArea v sp
def full (v : S) (sp origin : Nat) :=
  (sp+v.dp,sp+v.dp+8) :: (sp+v.tree,sp+v.tree+8) ::
  (sp+v.leaf,sp+v.leaf+4) :: (sp+v.zero,sp+v.zero+4) :: area v sp origin

structure Layout (v : S) : Prop where
  width : v.v.n = v.n ∧ v.node.n = v.n ∧ v.n ≤ 32 ∧ 0 < v.n
  size : 640 ≤ v.save ∧ v.save ≤ 1024 ∧ v.frame%16=0
  slots : v.pk+v.n ≤ v.save ∧ v.sk+v.n ≤ v.save ∧ v.ad2+20 ≤ v.save ∧
    v.tmp+32 ≤ v.save ∧ v.dest+v.n ≤ v.save ∧ v.vec+24 ≤ v.save
  one : v.secret.n=v.n ∧ v.secret.cache=v.vec+8 ∧ v.secret.pc < 2^47
  two : v.sibling.n=v.n ∧ v.sibling.d=v.vec ∧ v.sibling.cache=v.vec+8 ∧
    v.sibling.src=v.tmp ∧ v.sibling.pc < 2^47 ∧ v.sibling.pr=v.secret.pr
  sep : ∀ sp, Outside (sp+v.vec) 24 (localArea v sp)
  spare : ∀ sp, Outside (sp+v.stash) 8 [(sp-4096,sp),(sp+v.tmp,sp+v.tmp+32),
    (sp+v.vec,sp+v.vec+24),(sp+v.dest,sp+v.dest+v.n)] ∨ v.n≠24
  fixed : ∀ sp origin, bssEnd+4096 ≤ sp →
    Outside (sp+v.sk) v.n (area v sp origin) ∧ Outside (sp+v.pk) v.n (area v sp origin) ∧
    Outside (sp+v.ad2) 20 (area v sp origin) ∧ Outside (sp+v.k) 8 (area v sp origin) ∧
    Outside (sp+v.a) 8 (area v sp origin) ∧ Outside (sp+v.a4) 4 (area v sp origin) ∧
    Outside (sp+v.md) 8 (area v sp origin) ∧ Outside (sp+v.dp) 8 (area v sp origin) ∧
    Outside (sp+v.tree) 8 (area v sp origin) ∧ Outside (sp+v.leaf) 4 (area v sp origin) ∧
    Outside (sp+v.zero) 4 (area v sp origin)

macro "signF_layout" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  constructor <;> first | decide | (intros;simp [area,localArea,S.vec,S.tmp,S.dest] <;> omega)))

theorem layout16 : Layout s16 := by signF_layout
theorem layout24 : Layout s24 := by signF_layout
theorem layout32 : Layout s32 := by signF_layout

end SignF
end HarnessX86.Process
