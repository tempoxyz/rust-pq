import HarnessX86.JFrame
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}
open Serialize (J)
variable {j0 : J} {q : SignF.Input} {caller : State} {ra : Nat}

structure Output (m : Memory) (out : Nat) (sig : Bytes) : Prop where
  buffer : ∃ (ptr cap off : Nat), Vec m out ptr cap off sig ∧ Pool m off

theorem Join.run (b : Join v j0 i) (c : Code v) (pr : Verify.Profile v.s.v p)
    (e : Trailer v q.sp q.out ra caller s.mem)
    (pc : s.rip=BitVec.ofNat 64 v.done) (h : Result v q p s origin src)
    (fs : outBytes s.mem src p.forsSigBytes=q.fors p)
    (pt : src+p.forsSigBytes≤Arena.base+origin) (pb : Arena.base≤src)
    (out : s.mem.readLE (q.sp+v.s.out) 8=q.out)
    (r : outBytes s.mem (q.sp+v.s.r) v.n=xs) (budget : origin+760000≤limit) :
    ReachesRet image (BitVec.ofNat 64 ra) s fun t =>
      t.regs 4=BitVec.ofNat 64 (q.sp+v.s.frame) ∧ saved caller t ∧
      MemFrame s.mem t.mem (writesTo v q.sp q.out origin) ∧ Output t.mem q.out (assembled q p xs) := by
  obtain ⟨hp,cap,off,buf,_⟩ := h.vec
  obtain ⟨n,save,rOff,spot⟩ := b.matchSize
  have frame : j0.frame=v.s.frame := by rw [Serialize.J.frame,SignF.S.frame,save]
  obtain ⟨fsize,hsize,size⟩ := sizes c pr
  have len := totalSize (q:=q) c pr
  have space := signatureBound (q:=q) c pr
  have := buf.bound
  have := buf.vec.fits
  have := buf.start
  have := buf.pool.free
  have := Append.consts
  have hp0 := buf.vec.addr
  have top := e.top
  have := e.lo
  have := e.hi
  unfold SignF.S.frame at top
  obtain ⟨hb,ht,_⟩ := buf.range (by omega)
  refine chain (b.prepare s q.sp _ _ _ hp q.out pc h.sp h.len h.old h.out (by omega)
    (accessible_mono _ e.stack (by omega) (by unfold SignF.S.frame;omega)) hp0 buf.vec.pointer h.fs out) ?_
  rintro t tp ⟨t4,tg,mt⟩
  have ft : MemFrame s.mem t.mem [(q.sp+i,q.sp+i+8)] := by rw [mt];exact memFrame_writeLE' ..
  have ft0 := ft.mono (rs':=used v q.sp origin) (by simp [used];intros;omega)
  have et := e.pass ft0
  obtain ⟨fx,sep⟩ := b.facts s.mem q.sp p.forsSigBytes src (p.d*p.xmssSigBytes) hp q.out h.fs out hp0
  rw [← mt] at fx
  have pool := buf.pool.pass ft (by simp;omega) (by simp;omega)
  let z := args q p src hp
  have ctx : Serialize.Env j0 z off t.mem := by
    refine ⟨⟨?_,hsize,?_⟩,?_,et.al,?_,et.hi,?_,et.slot,pb,?_,by dsimp [z,args];omega,
      ?_,fx,by omega⟩ <;> dsimp only [z,args] <;> (try simp only [n,frame]) <;> first | exact et.top | exact et.stack | omega
  have result : Serialize.signature j0 z t.mem=assembled q p xs := by
    have data := buf.vec.value
    rw [len] at data
    unfold Serialize.signature Serialize.firstTwo Serialize.rand assembled
    dsimp only [z,args]
    rw [rOff,n,bytes_frame ft _ _ sep,r,bytes_frame ft _ _ (by simp;omega),fs,
      bytes_frame ft _ _ (by simp;omega),data]
  refine (b.code.correct ctx pool tp t4 tg caller (by dsimp only [z,args];rw [save];exact et.saves)
    (ret:=ra) (by dsimp only [z,args];rw [frame];exact et.back) et.small).mono ?_
  rintro u ⟨u4,k,fu,o⟩
  rw [result] at o
  obtain ⟨a,b1,b2,vb⟩ := o
  rw [frame] at u4
  have vec := b.code.layout.dim
  exact ⟨u4,k,ft0.trans fu (by simp [writesTo,used,Serialize.changes,Serialize.work,z,args];intros;omega),
    ⟨a,b1,b2,vb.vec,vb.pool⟩⟩

end SignHT
end HarnessX86.Process
