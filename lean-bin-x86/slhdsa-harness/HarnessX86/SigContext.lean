import HarnessX86.SigSpec
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Signing
open Arena
variable {s t u : State} {m m1 : Memory} {p : Spec.Params} {sk rand msg ctx sig : Bytes}
  {id par ret pc wrap after sp ptr cp pm n cap off len a : Nat}

def early (sp : Nat) := [(sp-264,sp),(Arena.base,cursor+8)]

theorem stackWrites (c : Wrapper p id pc par ret after) (lo : bssEnd+240000≤sp)
    (mt : t.mem=pushes s sp ret after) :
    MemFrame s.mem t.mem [(sp-56,sp)] ∧ t.mem.readLE (sp-56) 8=after ∧
    t.mem.readLE (sp-8) 8=ret := by
  obtain ⟨_,r,a⟩ := c.bound
  rw [mt,pushes]
  refine ⟨?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem Wrapper.run (c : Wrapper p id pc par ret after)
    (lo : bssEnd+240000≤sp) (hi : sp+224<2^47) (al : sp%16=0)
    (wr : s.mem.accessible (sp-240000) (240000+224) true) (rd : s.mem.accessible inputBase inputSize false)
    (g : Shared s.mem 0) (q : Verify.Params s.mem par p)
    (inp : Wire.Payload s.mem (4*p.n) p.n sk rand ctx msg)
    (rip : s.rip=BitVec.ofNat 64 (target id)) (op : s.regs 0=1#64)
    (h10 : s.regs 10=BitVec.ofNat 64 (3+4*p.n+p.n+ctx.length+msg.length))
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (hc : ctx.length<256)
    (hi0 : 3+4*p.n+p.n+ctx.length+msg.length<inputSize) :
    ReachesRet image (BitVec.ofNat 64 pc) s fun t =>
      ∃ ptr off, Input t p sp par ret ptr off sk rand (Spec.withContext msg ctx) := by
  let cp := ctxPtr p.n
  have cpLo : inputBase≤cp := by unfold cp ctxPtr Wire.ctxPtr Wire.start Wire.data;omega
  have cpHi : cp+ctx.length+msg.length≤bssEnd := by
    unfold cp ctxPtr Wire.ctxPtr Wire.start Wire.data bssEnd;omega
  have inp0 : inputBase≤Signing.start p.n ∧ Signing.start p.n+1≤inputBase+inputSize := by
    unfold Signing.start Wire.start Wire.data;omega
  have maxM : msg.length≤inputSize := by omega
  have static : inputBase≤Verify.seed ∧ Verify.seed+4*p.n+p.n≤bssEnd := by
    unfold Verify.seed bssEnd;omega
  have hp := q.top
  have grid : 0x200000+0x27db0≤Arena.base ∧ cursor+8=inputBase ∧ Arena.base+limit=cursor ∧
    inputBase≤bssEnd := by decide
  have amount : 0+msg.length+2048≤limit := by unfold inputSize at maxM;unfold limit;omega
  refine bind (c.start s sp msg.length ctx.length rip op h10 h4 hc hi0 inp.ctxLen
    (accessible_mono _ rd inp0.1 inp0.2) (by omega) (by omega)
    (accessible_mono _ wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨t4,t3,t7,t6,t2,t1,t8,mt⟩
  obtain ⟨f,return0,return1⟩ := stackWrites c lo mt
  have gt := g.pass f rt (by simp;omega) (by simp;omega)
  have sh : sp-144+88=sp-56 := by omega
  refine bind (Context.correct t (sp-144) (sp-40) (cp+ctx.length) cp 0 after msg ctx tp
    (by rw [sh];exact t4) t7 t6 t2 t1 t8 (by omega) (by omega) (by omega)
    (by rw [f.accessible];exact accessible_mono _ wr (by omega) (by omega))
    (by rw [f.accessible];exact accessible_mono _ wr (by omega) (by omega))
    ((f.accessible _ _ _).trans rd) cpLo (by omega) (by omega) cpHi
    ((bytes_frame f _ _ (by simp;omega)).trans inp.context)
    ((bytes_frame f _ _ (by simp;omega)).trans inp.message) hc gt.pool amount c.bound.2.2
    (by rw [sh];exact return0)) ?_
  rintro u up ru ⟨u4,sv,ptr,cap,off,_,ub,_,pos,pool,vec,fu⟩
  have := pool.free
  have f1 := f.trans fu (rs'':=early sp) (by simp [early,Context.writes,Context.work];intros;omega)
  have k := g.advance f1 (ru.trans rt) (by simp [early];omega) pool
  have pu := q.frame f1 (by simp [early];omega)
  have ra : u.mem.readLE (sp-8) 8=ret :=
    (fu.readLE _ _ (by simp [Context.writes,Context.work];omega)).trans return1
  rw [show sp-144+96=sp-48 by omega] at u4
  have hptr := vec.pointer
  have size := vec.len
  rw [show sp-40+8=sp-32 by omega] at hptr
  rw [show sp-40+16=sp-24 by omega] at size
  refine (c.jump u sp ptr _ up u4 (sv.r3.trans t3) (by omega) (by omega)
    (by rw [f1.accessible];exact accessible_mono _ wr (by omega) (by omega)) hptr size).mono ?_
  rintro w ⟨w4,w7,w6,w2,w1,mw⟩
  have bounds := vec.right pool pos
  have fit := vec.fits
  refine ⟨ptr,off,lo,hi,al,?_,?_,?_,by omega,?_,w4,w7,w6,w2,w1,?_,c.bound.2.1,?_,?_,
    bounds.1,by omega,?_,?_⟩
  · rw [mw,f1.accessible];exact wr
  · rw [mw,f1.accessible];exact rd
  · rw [mw];exact k
  · rw [mw];exact pu
  · rw [mw];exact ra
  · rw [mw,bytes_frame f1 _ _ (by simp [early];omega)];exact inp.first
  · rw [mw,bytes_frame f1 _ _ (by simp [early];omega)];exact inp.second
  · rw [Context.encoded_len];omega
  · rw [mw];exact vec.value

end Signing
end HarnessX86.Process
