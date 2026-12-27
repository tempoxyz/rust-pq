import HarnessX86.VForest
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

def adr (T L : Nat) : Spec.Adrs :=
  {{Spec.Adrs.zero with tree := T}.setTypeAndClear Spec.FORS_TREE with keypair := L}

def reconstructed (v : V) (p : Spec.Params) (m : Memory) (ptr T L : Nat) :=
  Spec.forsPkFromSig p (outBytes m v.fs p.forsSigBytes) (outBytes m ptr p.mdBytes)
    (outBytes m seed v.n) (adr T L)

theorem Branch.run (c : Branch v) (pr : Profile v p) (e : Area v sp s.mem)
    (w : Prepared v p s sp ptr T L) (pool : Pool s.mem off) (budget : off+72000 ≤ limit)
    (d : Digest p ptr off) (ht : T < 2^64) (hl : L < 2^32) :
    ReachesRet image (BitVec.ofNat 64 v.ft) s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-32) ∧ given v t p.xmssSigBytes p.forsSigBytes T L ∧
      Static v sp p t.mem ∧ (∃ last, last+3072*p.d ≤ limit ∧ Pool t.mem last) ∧
      MemFrame s.mem t.mem (internal v sp) ∧ root v t.mem sp = root v s.mem sp ∧
      outBytes t.mem (sp+v.node) v.n = reconstructed v p s.mem ptr T L := by
  have g := c.tail.route.layout
  have l := c.spots
  have lo := e.lo
  have sz := g.room.2
  have top := e.hi
  have fr : v.frame = v.save+56 := rfl
  have dh := pr.valid.d_le
  have len := pr.bound
  rw [pr.form] at len
  have countS := w.data.len
  rw [pr.form] at countS
  have md0 := pr.cut.2.2
  have mx := d.small
  obtain ⟨bfs,lfs⟩ := leftFits pr g
  obtain ⟨_,_,_,bs,ls⟩ := pr.fits g
  obtain ⟨_,_,bot,inp,_⟩ := Verify.bot
  refine bind (c.prepare s sp ptr p.forsSigBytes p.xmssSigBytes p.a p.k p.mdBytes (v.total p) T L
    w.pc w.stack w.values w.height w.bytes w.data.trees w.point countS len pr.valid.a_le pr.valid.k_le
    md0 ht hl (by omega) top (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨t4,t7,ta,tk,ts,tl,tm,k,mt⟩
  obtain ⟨f,ra,md1,seed1,ad1,span,tr,ly,ty,kp⟩ := packValid s.mem v g l (by omega : 40 ≤ sp)
    top ht hl (by omega : v.total p < 50000) p.mdBytes md0
  rw [← mt] at f ra md1 seed1 ad1 span tr ly ty kp
  have te := e.internal (fromDraft l f) rt
  have pool' := pool.pass f (by simp [draft];omega) (by simp [draft];omega)
  let z := v.fargs p sp ptr T L
  have addr : Forest.Point z t.mem := ⟨tr,ly,ty,kp⟩
  have tx := forestInputs g l pr te pool' (by omega) d ht hl addr
  have sf : z.sp+v.f.frame=sp-32 := by dsimp only [z,V.fargs];omega
  have q : Forest.In v.f z t := by
    refine ⟨?_,t7,ta,tk,ts,tl,tm,?_,?_,?_⟩
    · rw [sf,show sp-32-8=sp-40 by omega];exact t4
    · rw [sf];exact md1
    · rw [sf,show sp-32+8=sp-24 by omega];exact seed1
    · rw [sf,show sp-32+16=sp-16 by omega];exact ad1
  have prof : Forest.Profile v.f p z := ⟨pr.family,pr.width.trans g.n.symm,rfl,rfl⟩
  have ra' : t.mem.readLE (z.sp+v.f.frame-8) 8 = v.ft := by rw [sf,show sp-32-8=sp-40 by omega];exact ra
  refine (c.fors.correct tx tp q prof pr.pos.1 pr.pos.2 v.ft ra' g.after.2.1).mono ?_
  rintro u ⟨u4,su,fu,⟨last,lb,ub,pu⟩,out⟩
  have f0 := fromFo g lo fu
  have key := l.key
  have sep := c.tail.route.sep sp lo
  refine ⟨by rw [sf] at u4;exact u4,c.tail.keep k su,(w.after l f span).pass c.tail.route.sep lo f0,
    ⟨last,by omega,pu⟩,(fromDraft l f).trans (fromPath g f0) (fun _ _ h => ⟨h,h⟩),
    (rootEq v sp f0 sep.2.2.2.2.2).trans (rootEq v sp f (by simp [draft];omega)),?_⟩
  have := pr.cut.2.1
  dsimp only [V.fargs] at out
  rw [g.n,bytes_frame f v.fs p.forsSigBytes (by simp [draft];omega),
    bytes_frame f ptr p.mdBytes (by simp [draft];omega),bytes_frame f seed v.n (by simp [draft];omega)] at out
  exact out

end Verify
end HarnessX86.Process
