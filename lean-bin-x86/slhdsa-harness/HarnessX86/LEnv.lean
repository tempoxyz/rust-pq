import HarnessX86.LConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

def work (r : Shape) (z : Args) := [(z.sp-3880,z.sp+r.slot)]
def inner (r : Shape) (z : Args) (off : Nat) :=
  [(z.sp-3880,z.sp+r.frame-8),(Arena.base+off,cursor+8)]

def Away (r : Shape) (z : Args) (off a n : Nat) : Prop :=
  (a+n≤z.sp-3880 ∨ z.sp+r.frame+20≤a) ∧ (a+n≤Arena.base+off ∨ cursor+8≤a)

theorem bounds : 0x227db0≤Arena.base ∧ Arena.base≤cursor ∧ cursor+8≤bssEnd := by decide

structure Env (r : Shape) (z : Args) (m : Memory) (pk : Bytes) : Prop where
  lo : bssEnd+3880≤z.sp
  hi : z.sp+r.frame+20≤2^47
  align : z.sp%16=0
  height : 0<z.hp ∧ z.hp≤9
  layer : z.layer<2^32
  tree : z.tree<2^64
  kp : z.kp<2^32
  top : z.d+r.n≤2^47
  dst : z.sp+r.frame+20≤z.d
  write : m.accessible z.d r.n true
  seedTop : z.seed+(96+r.n)≤2^47
  seedAway : z.seed+(96+r.n)≤z.sp-3880 ∨ z.sp+r.frame+20≤z.seed
  sigTop : z.sig+r.sigLen z≤2^47
  sigAway : z.sig+r.sigLen z≤z.sp-3880 ∨ z.sp+r.frame+20≤z.sig
  sigRd : m.accessible z.sig (r.sigLen z) false
  seedRd : m.accessible z.seed (96+r.n) false
  stack : m.accessible (z.sp-3880) (3880+r.frame+20) true
  const : Constants m
  cached : Seed.Cached m z.seed r.n pk
  ctx : m.readLE (z.sp+r.frame) 8=z.seed
  tr : m.readLE (z.sp+r.frame+8) 8=z.tree
  ly : m.readLE (z.sp+r.frame+16) 4=z.layer

theorem Env.wr (e : Env r z m pk) (b : z.sp-3880≤a) (h : a+n≤z.sp+r.frame+20) :
    m.accessible a n true := accessible_mono _ e.stack b (by have := e.lo;omega)

theorem Env.rd (e : Env r z m pk) (b : z.sp-3880≤a) (h : a+n≤z.sp+r.frame+20) :
    m.accessible a n false := accessible_read_of_write _ (e.wr b h)

theorem Env.pass (e : Env r z m pk) (f : MemFrame m m1 rs)
    (rom : Outside 0x200000 0x27db0 rs) (seed : Outside z.seed (96+r.n) rs)
    (args : Outside (z.sp+r.frame) 20 rs) : Env r z m1 pk :=
  ⟨e.lo,e.hi,e.align,e.height,e.layer,e.tree,e.kp,e.top,e.dst,(f.accessible _ _ _).trans e.write,
    e.seedTop,e.seedAway,e.sigTop,e.sigAway,(f.accessible _ _ _).trans e.sigRd,
    (f.accessible _ _ _).trans e.seedRd,(f.accessible _ _ _).trans e.stack,
    e.const.pass f rom,e.cached.pass f seed,(f.readLE _ _ (args.of_sub (by omega) (by omega))).trans e.ctx,
    (f.readLE _ _ (args.of_sub (by omega) (by omega))).trans e.tr,
    (f.readLE _ _ (args.of_sub (by omega) (by omega))).trans e.ly⟩

theorem Env.keep (e : Env r z m pk) (l : Layout r) (f : MemFrame m m1 (work r z)) :
    Env r z m1 pk := by
  have := e.lo
  have := l.dist
  have := e.seedAway
  have p : 0x227db0≤bssEnd := by decide
  exact e.pass f (by simp [work];omega) (by simp [work];omega) (by simp [work];omega)

theorem Env.outer (e : Env r z m pk) (f : MemFrame m m1 (inner r z off))
    (h : z.seed+(96+r.n)≤Arena.base+off ∨ cursor+8≤z.seed) : Env r z m1 pk := by
  have := e.lo
  have := e.seedAway
  obtain ⟨a,b,c⟩ := bounds
  exact e.pass f (by simp [inner];omega) (by simp [inner];omega) (by simp [inner];omega)

theorem Env.sigOut (e : Env r z m pk) (l : Layout r) :
    Outside z.sig (r.sigLen z) (work r z) := by
  have := e.sigAway
  have := l.dist
  simp [work];omega

structure Inputs (r : Shape) (z : Args) (m : Memory) (pk : Bytes) (off a : Nat) : Prop where
  env : Env r z m pk
  pool : Pool m off
  budget : off+3072≤limit
  seed : z.seed+(96+r.n)≤Arena.base+off ∨ cursor+8≤z.seed
  sig : z.sig+r.sigLen z≤Arena.base+off ∨ cursor+8≤z.sig
  msg : Away r z off a r.n
  msgTop : a+r.n≤2^47
  msgRd : m.accessible a r.n false

structure Book (r : Shape) (z : Args) (m : Memory) : Prop where
  dst : m.readLE (z.sp+r.dst) 8=z.d
  ht : m.readLE (z.sp+r.ht) 4=z.hp

theorem Book.pass (e : Book r z m) (f : MemFrame m m1 rs)
    (d : Outside (z.sp+r.dst) 8 rs) (h : Outside (z.sp+r.ht) 4 rs) : Book r z m1 :=
  ⟨(f.readLE _ _ d).trans e.dst,(f.readLE _ _ h).trans e.ht⟩

end Sha.Recover
end HarnessX86.Process
