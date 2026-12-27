import HarnessX86.GApi
import HarnessX86.GStore
import HarnessX86.GSeed
import HarnessX86.GReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

structure Code (r : Row) : Prop where
  shape : Shape r.k
  row : Valid r
  api : Api r
  start : Start r.k
  store : Store r.k
  ret : Return r
  publicKey : Public r.k

theorem spilled (e : Space r.k sp s.mem) (d : Shape r.k) (a : Outer r sp s.mem sk prf pk)
    (h3 : s.regs 3=BitVec.ofNat 64 (sp+r.k.gap)) (h14 : s.regs 14=BitVec.ofNat 64 (sp+r.k.gap+128)) :
    Parent r sp (savedMem r.k s sp) sk prf pk := by
  have z := d.gap
  have sz := d.size
  have sl := d.slots
  have lo := e.min
  have hi := e.hi
  have f := savedFrame r.k s sp
  have b := spill_ok s (sp+r.k.frame-56) pushes
  have r3 := b 0 3 rfl
  have r14 := b 3 14 rfl
  rw [h3,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at r3
  rw [h14,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at r14
  exact ⟨(bytes_frame f _ _ (by simp;omega)).trans a.secret,
    (bytes_frame f _ _ (by simp;omega)).trans a.inputs.second,
    (bytes_frame f _ _ (by simp;omega)).trans a.inputs.third,r3,
    by rw [show sp+r.k.frame-32=sp+r.k.frame-56+8*3 by omega];exact r14,
    (f.readLE _ _ (by simp;omega)).trans a.ra,(f.readLE _ _ (by simp;omega)).trans a.ret⟩

theorem Code.run (c : Code r) (e : Space r.k sp s.mem) (data : Data r.k s.mem sk prf pk)
    (pc : s.rip=BitVec.ofNat 64 (target r.id)) (op : s.regs 0=0)
    (size : s.regs 1=BitVec.ofNat 64 (3*r.k.n)) (s4 : s.regs 4=BitVec.ofNat 64 (sp+r.k.gap)) :
    ReachesRet image (BitVec.ofNat 64 r.k.nodeRet) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ Outputs r.k sp t ∧ Space r.k sp t.mem ∧
      Parent r sp t.mem sk prf pk ∧ outBytes t.mem (sp+r.k.root) r.k.n=rootBytes r.p sk pk := by
  have lo := e.min
  have bss := e.lo
  have hi := e.hi
  have low : 0x227db0+12160≤sp := by unfold src at lo;omega
  have ns := c.shape.size
  have gap := c.shape.gap
  have sl := c.shape.slots
  have lay := c.row.layers
  have sz := c.shape.eq
  refine chain (c.api s sp pc op size s4 (by omega) hi e.al (e.wr (by omega) (by omega)) e.input) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,t3,t14,mt⟩
  obtain ⟨a,f⟩ := outer c.shape c.row e data mt
  have et := e.pass f (by simp;omega)
  have par := spilled et c.shape a t3 t14
  have es := et.pass (savedFrame r.k t sp) (by simp;omega)
  refine chain (c.start t sp r.p pk et tp ⟨t4,t7,t6,t2,t1,t8⟩ lay.1 lay.2 c.row.hp a.inputs.third) ?_
  rintro u up ⟨u4,ur,reg,m,mu,g,mg,cache,pub⟩
  have em := es.pass g (by simp;omega)
  have pm := par.pass c.shape g (by simp;omega) (by simp)
  let x := {t with mem:=m}
  have st : Tree.Stack r.k.node (args r.k sp r.p) m := by
    refine ⟨low,e.al,?_,?_,?_,?_,?_,?_,?_,?_,em.wr ?_ ?_,em.wr ?_ ?_,
      accessible_read_of_write _ (em.wr ?_ ?_),accessible_read_of_write _ (em.wr ?_ ?_),em.const⟩ <;>
      simp only [args,sz] <;> omega
  have cached : Seed.Cached m (args r.k sp r.p).seed r.k.node.size pk := by rw [sz];exact cache
  refine (Tree.call c.shape.tree c.row.good x u _ st cached up u4 ur c.row.fit c.row.hp mg
    c.shape.live.1 mu).mono ?_
  rintro v ⟨v4,sv,fv,out⟩
  change MemFrame m v.mem _ at fv
  simp only [args,sz] at fv
  change outBytes v.mem (sp+r.k.root) r.k.node.size=
    Tree.outcome r.p r.k.node (args r.k sp r.p) m pk 0 r.p.hp at out
  simp only [Tree.outcome,args,sz,pm.secret] at out
  refine ⟨v4,?_,em.pass fv (by simp;omega),pm.pass c.shape fv (by simp;omega) (by simp;omega),out⟩
  unfold persist at reg
  refine ⟨sv.r14.trans reg.1,?_⟩
  by_cases n : r.k.n=16
  · have early := c.shape.narrow n
    rw [ite_eq_left n]
    exact ⟨sv.r3.trans (by simpa only [ite_eq_left n] using reg.2),
      (fv.readLE _ _ (by simp;omega)).trans (pub n)⟩
  · rw [ite_eq_right n]
    have a := reg.2
    rw [ite_eq_right n] at a
    exact ⟨sv.r3.trans a.1,sv.r15.trans a.2⟩

end Sha.Gen
end HarnessX86.Process
