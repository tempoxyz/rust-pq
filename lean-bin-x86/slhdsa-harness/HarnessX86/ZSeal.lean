import HarnessX86.ZClean
import HarnessX86.ZPad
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

def finalArea (v : Z) (sp : Nat) :=
  [(sp-248,sp),(sp+v.aa,sp+v.aa+208),(sp+v.slot,sp+v.slot+v.width)]

structure Final (v : Z) : Prop where
  layout : Layout v
  gaps : Gaps v
  copy : Clone v
  clear : Clean v
  suffix : Pad v
  right : v.slot+v.width≤v.aa ∨ v.aa+208≤v.slot
  addr : v.slot+v.width≤v.s.out ∨ v.n=16

theorem final16 : Final z16 :=
  ⟨layout16,gaps16,clone16,clean16,pad16,by decide,by decide⟩
theorem final24 : Final z24 :=
  ⟨layout24,gaps24,clone24,clean24,pad24,by decide,by decide⟩
theorem final32 : Final z32 :=
  ⟨layout32,gaps32,clone32,clean32,pad32,by decide,by decide⟩

theorem Final.run (b : Final v) (e : SignF.Space v.s sp s.mem)
    (pc : s.rip=BitVec.ofNat 64 v.clone) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (oh : prior v s out) (ob : out<2^47) (lt : s.mem.readLE (sp+v.acc+200) 8<136) :
    ReachesRet image (BitVec.ofNat 64 v.perm) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 14=s.regs 14 ∧
      MemFrame s.mem t.mem (finalArea v sp) ∧ (v.n=16 → t.mem.readLE (sp+v.s.out) 8=out) ∧
      lanesAt t.mem (sp+v.aa)=Spec.Keccak.finalize (sponge s.mem (sp+v.acc)) := by
  have := e.lo
  have := e.hi
  have := b.layout.aa
  have := b.layout.key
  have := b.right
  have j : 0x230000≤bssEnd := by decide
  refine chain (b.copy s sp pc h4 (by omega) e.hi (e.wr (by omega) (by omega)) e.tables.copy) ?_
  rintro t tp ⟨t4,t7,t6,t2,sv,mt⟩
  refine bind (copy_call s t sp (sp+v.aa) (sp+v.acc) v.back tp t4 t7 t6 t2 mt
    (by omega) (by omega) b.layout.addresses.1 (by omega) (by omega) (by omega) (by omega) (by omega)
    (e.wr (by omega) (by omega)) (e.rd (by omega) (by omega)) (e.wr (by omega) (by omega))) ?_
  rintro u up ru ⟨u4,su,fu,eq⟩
  let pos := s.mem.readLE (sp+v.acc+200) 8
  have posU : u.mem.readLE (sp+v.aa+200) 8=pos := congrArg Prod.snd eq
  have k := sv.trans su
  have ou := oh.pass b.gaps ⟨u4.trans h4.symm,k.r3,k.r5,k.r13,k.r14⟩
  refine bind (b.clear u sp pos out up u4 e.al e.hi
    (by rw [fu.accessible];exact e.wr (by omega) (by omega)) posU lt ou ob) ?_
  rintro w wp rw0 ⟨kw,fw,ow⟩
  have ew := (sponge_frame fw (sp+v.aa) (by simp;omega)).trans eq
  have posW : w.mem.readLE (sp+v.aa+200) 8=pos := congrArg Prod.snd ew
  have tc := e.tables.frame (fu.trans fw (rs'':=finalArea v sp)
    (by simp [finalArea];intros;omega)) (by rw [rw0,ru,mt];rfl) (by simp [finalArea];omega)
  refine chain (b.suffix w sp pos wp (kw.1.trans u4) (by omega) e.hi
    (by rw [fw.accessible,fu.accessible];exact e.wr (by omega) (by omega))
    posW lt (fun n => (ow n).1)) ?_
  rintro x xp ⟨x4,x7,x3,x5,x14,mx⟩
  refine (pad_call w x sp (sp+v.aa) pos v.perm xp x4 x7 mx b.layout.addresses.2.1 b.gaps.ret
    (by omega) (by omega) (by omega)
    (by rw [fw.accessible,fu.accessible];exact e.wr (by omega) (by omega))
    (by rw [fw.accessible,fu.accessible];exact e.wr (by omega) (by omega)) tc.data lt posW).mono ?_
  rintro y ⟨y4,sy,fy,ey⟩
  rw [ew] at ey
  have g := fw.trans fy (rs'':=finalArea v sp) (by simp [finalArea];intros;omega)
  refine ⟨y4,sy.r3.trans (x3.trans (kw.2.1.trans k.r3)),sy.r5.trans (x5.trans (kw.2.2.1.trans k.r5)),
    sy.r14.trans (x14.trans (kw.2.2.2.2.trans k.r14)),
    fu.trans g (by simp [finalArea];intros;omega),?_,ey⟩
  intro n
  have h := b.right
  simp [Z.slot,Z.width,n] at h
  exact (fy.readLE _ _ (by simp;omega)).trans (ow n).2

end PrfMsg
end HarnessX86.Process
