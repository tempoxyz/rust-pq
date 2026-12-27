import HarnessX86.VEngine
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

variable {par ml : Nat}
def transferZone (v : V) (sp : Nat) := [(sp-24,sp),(sp+v.root,sp+v.root+v.n)]

theorem transferArea (f : MemFrame m m1 (transferZone v sp)) :
    MemFrame m m1 (privateUse v sp) :=
  f.mono (by simp [transferZone,privateUse];intros;omega)

structure Calling (v : V) (p : Spec.Params) (s : State) (sp par ptr ml : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (sp-24)
  dst : s.regs 7 = BitVec.ofNat 64 (sp+v.ho)
  size : s.regs 6 = BitVec.ofNat 64 p.m
  r : s.regs 2 = BitVec.ofNat 64 v.signature
  pk : s.regs 1 = BitVec.ofNat 64 seed
  root : s.regs 8 = BitVec.ofNat 64 (seed+v.n)
  msg : s.regs 9 = BitVec.ofNat 64 ptr
  body : initially v s par p.xmssSigBytes p.forsSigBytes p.a
  sz : s.mem.readLE (sp-16) 8 = ml
  ret : s.mem.readLE (sp-24) 8 = v.hm

theorem Engine.prepare (c : Engine v p) (e : Area v sp s.mem) (q : Params s.mem par p)
    (pc : s.rip = BitVec.ofNat 64 v.ct) (h : InContext v p sp par s)
    (src : s.mem.readLE (sp+v.co+8) 8 = ptr) (len : s.mem.readLE (sp+v.co+16) 8 = ml)
    (small : ml < 2^47) :
    ReachesRet image (BitVec.ofNat 64 v.h.pc) s fun t =>
      Calling v p t sp par ptr ml ∧ MemFrame s.mem t.mem (transferZone v sp) ∧
      Verify.root v t.mem sp = outBytes s.mem (seed+v.n) v.n := by
  have g := c.code.branch.tail.route.layout
  have pr := c.code.pr
  have lo := e.lo
  have top := e.hi
  have pt := q.top
  have ro : 0x2034ec ≤ bssEnd := by decide
  have bound := c.layout.bounds
  refine bind (c.size s sp par ptr ml pc h.stack h.kept top (e.wr (by omega) (by omega))
    (by rw [pr.size];exact h.data.len) src len) ?_
  rintro t tp rt ⟨⟨t4,x,t9,t0⟩,mt⟩
  rw [pr.stride,pr.fors] at x
  refine chain (c.root t sp tp t4 lo top (by rw [mt];exact e.wr (by omega) (by omega))
    (by rw [mt];exact e.input)) ?_
  rintro u up ⟨u4,sv,u9,u0,mu⟩
  rw [mt] at mu
  obtain ⟨f,key⟩ := rootStored v s.mem sp
  rw [← mu] at key f
  have code : passed v u sp par p.xmssSigBytes p.forsSigBytes p.a ptr ml :=
    ⟨u4,c.keepMore x sv,u9.trans t9,fun h => (u0 h).trans (t0 h)⟩
  refine (c.feed u sp par _ _ _ _ _ p.m up code (by omega) top small
    ((f.accessible _ _ _).trans (e.wr (by omega) (by omega))) (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ q.read (by omega) (by omega)))
    ((f.readLE _ _ (by simp;omega)).trans q.digest)
    ((f.readLE _ _ (by simp;omega)).trans len)).mono ?_
  rintro r ⟨r4,r7,r6,r2,r1,r8,r9,k,mr⟩
  have fr : MemFrame u.mem r.mem [(sp-24,sp)] := by
    rw [mr,hashArgs]
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  have := g.after.2.2.2
  refine ⟨⟨r4,r7,r6,r2,r1,r8,r9,k,?_,?_⟩,f.trans fr (by simp [transferZone];intros;omega),
    (rootEq v sp fr (by simp <;> omega)).trans key⟩
  · rw [mr,hashArgs,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self];omega
  · rw [mr,hashArgs,readLE_writeLE_self];omega

end Verify
end HarnessX86.Process
