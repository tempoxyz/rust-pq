import HarnessX86.LBlock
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
variable {j0 idx h : Nat}

/-- The two larger builds form a single SHA-512 block inline before
    calling the shared compression routine. -/
structure Wide (r : Shape) where
  known : Real r
  big : r.n≠16
  fit : r.adr+64≤r.buf
  build : State → Args → Nat → Nat → Memory
  before : ∀ (s : State) (z : Args) (i idx : Nat),
    s.rip=BitVec.ofNat 64 r.body → pathRegs r z s i idx → pathBook r z s.mem →
    i<z.hp → z.hp≤9 → idx<2^32 →
    1400≤z.sp → z.sp+r.frame+20≤2^47 → z.layer<2^32 →
    s.mem.accessible (z.sp-8) (8+r.frame+20) true →
    s.mem.readLE (z.sp+r.frame) 8=z.seed → s.mem.readLE (z.sp+r.frame+16) 4=z.layer →
    sibling r z i+r.n≤2^47 →
    (sibling r z i+r.n≤z.sp-3880 ∨ z.sp+r.frame+20≤sibling r z i) →
    s.mem.accessible (sibling r z i) r.n false →
    ReachesRet image 0x211600#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+r.adr) ∧
      t.regs 6=BitVec.ofNat 64 z.seed ∧ t.regs 2=BitVec.ofNat 64 (z.sp+r.buf) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧ pending r z t i idx ∧
      t.mem=(build s z i idx).writeLE (z.sp-8) 8 r.latch
  written : ∀ (s : State) (z : Args) (i idx : Nat),
    MemFrame s.mem (build s z i idx) [(z.sp+r.buf,z.sp+r.buf+128)] ∧
    outBytes (build s z i idx) (z.sp+r.buf) 128=assembled r s z i idx

theorem agree (h : Real r) (big : r.n≠16) (hp : Params p r) (lp : pk.length=r.n) :
    combined r z s.mem p pk (node r z.sp s) i idx =
      (Digest.D64.serialize (Spec.SHA512.compress (Seed.long pk r.n) (assembled r s z i idx))).take r.n := by
  have sm : r.n≤32 := (layout h).known.shape.small
  have ln : (node r z.sp s).length=r.n := node_size h
  have ls : (other r z s.mem i).length=r.n := out_len ..
  unfold combined assembled pair
  split
  · exact Tree.group_spec (n:=r.n) hp.family hp.n big sm lp ln ls _
  · exact Tree.group_spec (n:=r.n) hp.family hp.n big sm lp ls ln _

theorem Wide.step (w : Wide r) : Step r := by
  intro p pk s z i idx hp e pc gs bk hi jb
  have l := layout w.known
  have lo := e.lo
  have hs := e.hi
  have fr := l.dist
  have sz := l.fits
  have fit := w.fit
  have sb := e.seedTop
  have ne := e.seedAway
  have rom : 0x227db0≤bssEnd := by decide
  obtain ⟨sh,sep,rd⟩ := slice e hi
  refine chain (w.before s z i idx pc gs bk hi e.height.2 jb (by omega) hs e.layer
    (e.wr (by omega) (by omega)) e.ctx e.ly sh sep rd) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,pend,mt⟩
  let x := {s with mem:=w.build s z i idx}
  obtain ⟨f,value⟩ := w.written s z i idx
  have fx : MemFrame s.mem x.mem [(z.sp+r.buf,z.sp+r.buf+128)] := f
  have ex := e.keep l (fx.mono (by simp [work];intros;omega))
  refine (call64 x t z.sp (z.sp+r.adr) z.seed (z.sp+r.buf) 0 128 r.latch tp t4 t7 t6 t2 t1 t8 mt
    (by omega) (by omega) l.latch (by omega) (by omega) (by omega) (by decide)
    (by omega) (by omega) (by omega) (ex.wr (by omega) (by omega)) (ex.wr (by omega) (by omega))
    (accessible_mono _ ex.seedRd (by omega) (by omega)) (ex.rd (by omega) (by omega))
    ex.const (ex.cached.second w.big) (Seed.long_len _ _)).mono ?_
  rintro u ⟨u4,gu,fu,bu⟩
  have eq : outBytes x.mem (z.sp+r.buf+0) 128=assembled r s z i idx := value
  rw [eq] at bu
  refine ⟨u4,pending.pass w.known pend gu,fx.trans fu ?_,?_⟩
  · simp [trail,Shape.wide,ite_eq_right w.big];intros;omega
  rw [result,ite_eq_right w.big]
  exact ⟨_,bu,W64.compress_size ..,agree w.known w.big hp e.cached.len⟩

end Sha.Recover
end HarnessX86.Process
