import HarnessX86.ZSlots
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

variable {T L : Nat}

structure Built (v : Z) (p : Spec.Params) (s : State) (sp out ptr T L : Nat) (pk : Bytes) : Prop where
  slots : Slots v sp out p.a L s.mem
  point : Pair v sp T L s.mem
  pub : outBytes s.mem (sp+v.s.pk) v.n=pk
  tree : s.mem.readLE (sp+v.s.ad2) 8=T
  typ : s.mem.readLE (sp+v.s.ad2+8) 8=0x300000000
  key : s.mem.readLE (sp+v.s.ad2+16) 4=L
  head : BaseB.Head v.s.b ⟨sp,p.a,p.k,ptr,p.mdBytes,BitVec.ofNat 64 T⟩ s 0 0 0 0 4

theorem Execute.run (c : Execute v) (e : SignF.Space v.s sp s.mem) (hp : p.Valid)
    (pc : s.rip=BitVec.ofNat 64 v.formPC) (h : Parsed v p s sp out ptr T L)
    (dest : v.n≠32 → s.mem.readLE (sp+v.s.out) 8=out)
    (r : s.mem.accessible inputBase inputSize false) (pb : v.pub+v.n≤bssEnd)
    (ob : out<2^47) (ht : T<2^64) (hl : L<2^32) :
    ReachesRet image (BitVec.ofNat 64 v.s.b.head) s fun t =>
      MemFrame s.mem t.mem (later v sp) ∧ Built v p t sp out ptr T L (outBytes s.mem v.pub v.n) := by
  have g := c.safe
  have lo := e.lo
  have top := e.hi
  have := g.shape.vals
  have wr := e.wr (x:=sp) (y:=v.s.save) (by omega) (by omega)
  refine chain (c.form s sp out p.a ptr T L pc h.reg lo e.al top wr r ht hl) ?_
  rintro t tp ⟨rt,mt⟩
  refine chain (c.clone t sp tp rt.1 top (by rw [mt];exact wr)) ?_
  rintro u up ⟨k,u4,u9,mu⟩
  obtain ⟨f,pair,pub,tree,typ,key⟩ := assembledAddrs g.shape (by omega) pb ht hl mt mu
  obtain ⟨_,_,ko,ao⟩ := g.shape.places sp
  have ka := (f.readLE _ _ ko).trans h.plan.treeCount
  have aa := fun n => (f.readLE _ _ ao).trans (h.plan.level n)
  have h0 := fun n => (f.readLE _ _ (g.old sp)).trans (dest n)
  refine (c.digits u sp out p.a p.k ptr p.mdBytes T L up
    (c.more _ _ _ _ _ _ _ _ rt k u4 u9) top ((f.accessible _ _ _).trans wr) ka aa
    hp.a_pos hp.a_le hp.k_pos hp.k_le ob hl).mono ?_
  rintro w ⟨regs,mw⟩
  obtain ⟨fw,data⟩ := c.facts u.mem sp out p.a L ob hp.a_le hl h0 aa
  rw [← mw] at fw data
  obtain ⟨ad,ad2,pk⟩ := g.tail sp
  exact ⟨f.trans fw (by intro a n q;rw [later,Janus.outside_append] at q;exact q),
    data,pair.pass fw ad,(bytes_frame fw _ _ pk).trans pub,
    (fw.readLE _ _ (ad2.of_sub (by omega) (by omega))).trans tree,
    (fw.readLE _ _ (ad2.of_sub (by omega) (by omega))).trans typ,
    (fw.readLE _ _ (ad2.of_sub (by omega) (by omega))).trans key,regs⟩

theorem Pair.point (e : Pair v sp T L m) (z : Forest.Args)
    (a : z.ad=sp+v.s.ad) (t : z.tree=T) (l : z.layer=0) (j : z.kp=L) : Forest.Point z m := by
  have h := e.kind
  have b := readLE_lt m (sp+v.s.ad+8) 4
  rw [readLE_add _ _ 4 4] at h
  constructor <;> rw [a]
  · exact e.tree.trans t.symm
  · rw [l];omega
  · rw [show sp+v.s.ad+12=sp+v.s.ad+8+4 by omega];omega
  · exact e.leaf.trans j.symm

end PrfMsg
end HarnessX86.Process
