import HarnessX86.FTip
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

theorem Tip.hashLeaf (c : Tip f) (v : Env f z s.mem ptr ds) (h : AtHead f z s i)
    (pc : s.rip = BitVec.ofNat 64 f.head) (il : i < z.k) (prof : Profile f p z) :
    let idx := index i z.a ds[i]!
    ReachesRet image (BitVec.ofNat 64 f.leaf) s fun t =>
      NodePre f z t i idx ∧ MemFrame s.mem t.mem (nodeAreas f z.sp) ∧
        outBytes t.mem (z.sp+f.x) f.n = leafVal f p z s.mem i idx := by
  intro idx
  have e := v.space
  have g := c.path.layout
  have := e.lo
  have := e.hi
  have := e.k
  have := e.seedAway
  have := e.sigAway
  have := e.sigTop
  have := g.low
  have := g.along
  have := g.between
  have := g.above
  have := c.idx
  have := c.pair
  have fr : f.frame=f.acc+264 := rfl
  have bot : 0x230000 ≤ bssEnd := by decide
  have jb : idx < 2^32 := (v.digit il).1
  obtain ⟨_,hi,lim⟩ := cut e il
  obtain ⟨a,ent,call⟩ := c.first
  refine chain (ent s z ptr i ds v pc h il) ?_
  rintro t tp ⟨ht,t15,t1,mt⟩
  refine bind (call t z ptr i idx (offset i z.a) tp ht.toCore t15 ht.counter t1 (by omega)
    jb hi lim e.sigTop (by omega) (by omega) (by rw [mt];exact e.wr (by omega) (by omega))
    e.tree e.layer e.kp (by rw [mt];exact v.book.table)) ?_
  rintro u up ru ⟨su,u4,u7,u6,u2,u1,mu⟩
  rw [mt] at mu ru
  obtain ⟨fu,ra,stored,keep,adrs0⟩ := c.facts e (by omega) jb hi mu
  let addr := z.sig+offset i z.a*f.n
  have ax : Hash.Slice u.mem z.sp addr f.n := by
    unfold addr
    exact ⟨by omega,by omega,(fu.accessible _ _ _).trans (accessible_mono _ e.sig (by omega) (by omega))⟩
  refine (c.hash.call g.width u z.sp (z.sp+f.x) z.seed (z.sp+f.aa) addr addr f.leaf up u4 u7 u6 u2 u1
    (fun he => by rw [g.one] at he;contradiction) ra g.leafPc (by omega) e.align (by omega) (by omega)
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((fu.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    (e.const.frame fu ru (by simp [localLeaf];omega))
    ⟨e.seedTop,by omega,(fu.accessible _ _ _).trans e.seed⟩
    ⟨by omega,by omega,(fu.accessible _ _ _).trans (e.rd (by omega) (by omega))⟩ ax ax).mono ?_
  rintro w ⟨w4,sw,fw,out⟩
  have stay := su.trans sw
  have dry : outBytes u.mem addr f.n = outBytes s.mem addr f.n :=
    bytes_frame fu _ _ (by unfold addr;simp [localLeaf];omega)
  have seed := bytes_frame fu z.seed f.n (by simp [localLeaf];omega)
  refine ⟨⟨stay.r15.trans t15,ht.toCore.saved g stay w4,(fw.readLE _ _ (by simp;omega)).trans keep,
    (fw.readLE _ _ (by simp;omega)).trans stored⟩,
    fu.trans fw (by simp [nodeAreas,climbAreas,hashAreas,block,localLeaf];intros;omega),out.trans ?_⟩
  simp only [Hash.message,Hash.extra,g.one,g.width,leafVal,Spec.F,prof.family,prof.width,
    Bool.false_eq_true,ite_false,seed,dry,adrs0,addr]

end Forest
end HarnessX86.Process
