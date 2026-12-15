import HarnessX86.Wire
import HarnessX86.VSend
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000


/-- Algorithm 24 from _start through exit(0). There is no validity
hypothesis on a signature, only a size requirement imposed by the framing. -/
def VerifyCorrect (id : Nat) (p : Spec.Params) : Prop :=
  ∀ (pk sig ctx msg : Bytes), pk.length = 2*p.n → sig.length = p.sigBytes → ctx.length < 256 →
    3+2*p.n+p.sigBytes+ctx.length+msg.length < inputSize →
    ElfCorrect (2 :: BitVec.ofNat 8 id :: Wire.encode pk sig ctx msg)
      [if Spec.slhVerify p msg sig ctx pk then 1#8 else 0#8] 0

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

variable {id par : Nat}

structure ProgramOK (v : V) (p : Spec.Params) (id par ret : Nat) : Prop where
  engine : Engine v p
  constants : Constant par p
  enter : Wire.Invoke id v.pc par ret (2*v.n) p.sigBytes
  send : Send ret
  index : id < 12
  result : ret < 2^47

theorem ProgramOK.elf (c : ProgramOK v p id par ret) : VerifyCorrect id p := by
  intro pk sig ctx msg hpk hsig hc hi b hb
  have pr := c.engine.code.pr
  have l := c.engine.code.branch.tail.route.layout
  have idb := c.index
  have sel : (BitVec.ofNat 8 id).toNat = id := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sz := Wire.size pk sig ctx msg hpk hsig
  rw [pr.width] at hpk hi sz
  refine dispatch b hb 2 (BitVec.ofNat 8 id) (Wire.encode pk sig ctx msg) _ 0
    (by rw [sz];exact hi) (by rw [sel];exact idb) ?_
  intro s h
  have inp := Wire.payload h hpk hsig hc hi
  obtain ⟨sp,h4,lo,top,al,stk,rd⟩ := Wire.stack hb h
  let cp := Wire.ctxPtr (2*v.n) p.sigBytes
  have lowC : inputBase ≤ cp := by unfold cp Wire.ctxPtr Wire.start Wire.data;omega
  have highC : cp+ctx.length+msg.length ≤ bssEnd := by
    unfold bssEnd cp Wire.ctxPtr Wire.start Wire.data;omega
  have below : inputBase ≤ Wire.start (2*v.n) p.sigBytes := by unfold Wire.start Wire.data;omega
  have rich : Wire.start (2*v.n) p.sigBytes+1 ≤ inputBase+inputSize := by
    unfold Wire.start Wire.data;omega
  refine Process.via (c.enter s sp msg.length ctx.length (by rw [← sel];exact h.pc) h.opReg
    (by rw [h.count,sz]) h4 hc hi inp.ctxLen (accessible_mono _ rd below rich)
    (by omega) (by omega) (accessible_mono _ stk (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,t9,mt⟩
  have f : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact (memFrame_writeLE' _ _ _ _).mono (by simp;intros;omega)
  have rt : t.mem.regions = s.mem.regions := by rw [mt];rfl
  have q := paramsAt h c.constants
  have bounded : 0x2034ec ≤ bssEnd ∧ cursor+8 ≤ bssEnd := by decide
  have qp := q.top
  have pt := q.frame f (by simp;omega)
  have gt := h.shared.pass f rt (by simp;omega) (by simp;omega)
  let x := sp-v.frame
  have := l.sizeSP
  have eq : x+v.frame=sp := Nat.sub_add_cancel (by omega)
  have e : Area v x t.mem :=
    ⟨by omega,by omega,by omega,(f.accessible _ _ _).trans (accessible_mono _ stk (by omega) (by omega)),
      (f.accessible _ _ _).trans rd,gt.const⟩
  have sl : Slices t.mem (cp+ctx.length) cp msg ctx := by
    refine ⟨by omega,highC,lowC,by omega,hc,?_,?_⟩
    · exact (bytes_frame f _ _ (by simp;omega)).trans inp.message
    · exact (bytes_frame f _ _ (by simp;omega)).trans inp.context
  have start : Start v t x par (cp+ctx.length) msg.length cp ctx.length p.sigBytes :=
    ⟨by rw [eq];exact t4,t7,t6,t2,t1,t8,t9⟩
  have ra : t.mem.readLE (x+v.frame-8) 8 = ret := by
    rw [mt,eq,readLE_writeLE_self];have := c.result;omega
  have sigTop : v.signature+p.sigBytes ≤ bssEnd := (pr.fitsInput l).2.1
  have keyTop : seed+2*v.n ≤ bssEnd := by unfold V.signature at sigTop;omega
  have key : outBytes t.mem seed (2*v.n) = pk := (bytes_frame f _ _ (by simp;omega)).trans inp.first
  have sigEq : outBytes t.mem v.signature p.sigBytes = sig :=
    (bytes_frame f _ _ (by simp;omega)).trans inp.second
  refine Process.via (c.engine.correct e gt pt sl tp start ret ra c.result) ?_
  rintro u up ⟨u4,_,fu,out⟩
  rw [eq] at u4
  rw [key,sigEq] at out
  exact c.send.done up u4 _ out (by omega) (by omega)
    ((fu.accessible _ _ _).trans ((f.accessible _ _ _).trans (accessible_mono _ stk (by omega) (by omega))))

end Verify
end HarnessX86.Process
