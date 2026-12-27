import HarnessX86.YWide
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

structure Wide (c : Code) where
  known : known c
  kind : c.size≠16
  localEq : c.localSz=216
  childEq : c.children=46
  destEq : c.dest=16
  build : Memory → Args → Nat → Nat → Memory
  start : ∀ (s : State) (z : Args) (i h : Nat), s.rip=BitVec.ofNat 64 c.right →
    s.regs 4=BitVec.ofNat 64 z.sp → tmp c z s i h → s.mem.readLE (z.sp+272) 4=z.layer →
    8≤z.sp → z.sp+276≤2^47 → i<2^32 → h+1<2^32 → z.layer<2^32 → z.tree<2^64 →
    s.mem.accessible (z.sp-8) 284 true →
    ReachesRet image 0x211600 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ t.regs 7=BitVec.ofNat 64 (z.sp+152) ∧
      t.regs 6=BitVec.ofNat 64 z.seed ∧ t.regs 2=BitVec.ofNat 64 (z.sp+24) ∧
      t.regs 1=128#64 ∧ t.regs 8=0#64 ∧
      t.mem=(build s.mem z i h).writeLE (z.sp-8) 8 c.joined
  bytes : ∀ (m : Memory) (z : Args) (i h : Nat),
    MemFrame m (build m z i h) [(z.sp+24,z.sp+152)] ∧
    outBytes (build m z i h) (z.sp+24) 128 =
      group (parentAddress z i h) (outBytes m (z.sp+46) c.size) (outBytes m (z.sp+(46+c.size)) c.size)
  finish : ∀ {v : List Spec.SHA512.Word} (s : State) (sp d : Nat),
    s.rip=BitVec.ofNat 64 c.joined → s.regs 4=BitVec.ofNat 64 sp →
    s.mem.readLE (sp+16) 8=d → sp+216≤2^47 → d+c.size≤2^47 →
    s.mem.accessible sp 216 true → s.mem.accessible d c.size true →
    Bank s.mem (sp+152) v → v.length=8 →
    ReachesRet image (BitVec.ofNat 64 c.epilogue) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem [(d,d+c.size)] ∧
      outBytes t.mem d c.size=(Digest.D64.serialize v).take c.size

def big24 : Wide n24 :=
  ⟨Or.inr (Or.inl rfl),by decide,rfl,rfl,rfl,parent24,wide24,construct24,flush24⟩

def big32 : Wide n32 :=
  ⟨Or.inr (Or.inr rfl),by decide,rfl,rfl,rfl,parent32,wide32,construct32,flush32⟩

theorem Wide.merge (w : Wide c) : Merge c := by
  intro s p z pk i h hp e b pc h4 r info arg bi bh
  have l := layout w.known
  have lo := e.lo
  have fl := floor (h+1)
  have top := e.top
  have ds := e.dest
  have pkb := e.pkLo
  have pkhi := e.pkHi
  have fr : c.frame=272 := by rw [Code.frame,w.localEq]
  have localSz := w.localEq
  rw [fr] at arg
  refine chain (w.start s z i h pc h4 r arg (by omega) (by omega) bi bh e.layer e.tree
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,mt⟩
  let x := {s with mem:=w.build s.mem z i h}
  obtain ⟨f,dat⟩ := w.bytes s.mem z i h
  have fx : MemFrame s.mem x.mem [(z.sp+24,z.sp+152)] := f
  have ex := e.pass fx (by simp;omega)
  have bx := b.pass fx (by simp;omega)
  refine chain (call64 x t z.sp (z.sp+152) z.seed (z.sp+24) 0 128 c.joined tp t4 t7 t6 t2 t1 t8 mt
    (by omega) (by omega) l.joined (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (ex.wr (by omega) (by omega)) (ex.wr (by omega) (by omega))
    (accessible_mono _ ex.pkRead (by omega) (by omega))
    (accessible_read_of_write _ (ex.wr (by omega) (by omega)))
    ex.const (bx.second w.kind) (Seed.long_len _ _)) ?_
  rintro u up ⟨u4,_,fu,bu⟩
  have j : MemFrame s.mem u.mem [(z.sp-1400,z.sp),(z.sp+24,z.sp+216)] :=
    fx.trans fu (by simp;intros;omega)
  have d := info.1
  rw [w.destEq] at d
  refine (w.finish u z.sp z.d up u4 ((j.readLE _ _ (by simp <;> omega)).trans d)
    (by omega) e.hi ((j.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((j.accessible _ _ _).trans e.write) bu (W64.compress_size _ _)).mono ?_
  rintro y ⟨y4,g,out⟩
  refine ⟨y4,j.trans g (by simp [result];intros;omega),?_⟩
  change outBytes x.mem (z.sp+24) 128=_ at dat
  rw [Nat.add_zero,dat] at out
  rw [pair,w.childEq,Nat.add_assoc,group_spec hp.family (show p.n=c.size from hp.n) w.kind l.small
    b.len (out_len _ _ _) (out_len _ _ _)]
  exact out

end Sha.Tree
end HarnessX86.Process
