import HarnessX86.MHTail
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 950000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

variable {s0 : State} {p : Spec.Params}

theorem smallTail (e : Env c16 z s.mem) (pc : s.rip=0x208584#64)
    (b : Book c16 z s0 s.mem) (g : sinkRegs c16 z s (Arena.base+off)) (o : z.origin≤off)
    (cost : off+c16.outer≤z.origin+2048) (p : Pool s.mem (off+c16.outer))
    (val0 : outBytes s.mem (Arena.base+off) c16.outer=z.outer c16)
    (ra : s0.mem.readLE (z.sp+c16.frame-8) 8=ret) (hr : ret<2^47) :
    Complete c16 z s0 s ret (z.hash c16) := by
  have hi := e.top
  have lo := e.space.low
  have room := e.room
  have d := e.dst
  have et : Scratch.Space z.sp 464 s.mem := by
    refine ⟨lo,by simp [c16] at hi;omega,e.space.align,e.wr (by omega) (by simp [c16];omega),e.space.rom⟩
  have c : c16.outer=64 := rfl
  rw [c] at cost
  refine (Mgf.inline32 (xs:=z.outer c16) s0 s z.sp z.d (Arena.base+off) (off+64) z.want ret pc g.1 g.2.1 g.2.2.1
    b.want b.dst b.slots0 et p ⟨by omega,by omega,by decide,by decide,by omega⟩ val0 e.want.1
    e.want.2 d e.end0 e.write (b.ra.trans ra) hr).mono ?_
  rintro u ⟨u4,gu,fu,last,lb,ub,pu,vu⟩
  exact ⟨u4,gu,fu.mono (by simp [effect,changes,Mgf.effect,Mgf.lowSize,c16];intros;omega),
    last,by omega,by omega,pu,vu⟩

theorem completes (h : Real q) (e : Env q z s.mem) (p : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(q.frame-8)))
    (rg : initialRegs z s) (len0 : s.mem.readLE (z.sp+q.frame) 8=z.len)
    (ra : s.mem.readLE (z.sp+q.frame-8) 8=ret) (hr : ret<2^47) :
    Complete q z s s ret (z.hash q) := by
  refine chain (digestSeed h e p pc h4 rg len0) ?_
  rintro t tp ⟨f,b,off,g,o,c,pt,val0⟩
  have et := e.pass h.layout f
  have finish0 : Complete q z s t ret (z.hash q) := by
    rcases h with rfl|w
    · exact smallTail et tp b g o c pt val0 ra hr
    · exact wideTail w et tp b g o c pt val0 ra hr
  refine finish0.mono ?_
  rintro u ⟨u4,gu,fu,bu⟩
  exact ⟨u4,gu,f.trans fu (by simp [effect,changes];intros;omega),bu⟩

/-- H_msg including both first-block paths, all vector growth paths,
    MGF1 counters, truncation, and the shared tail call on categories 3 and 5.
    The caller supplies the domain-separated message (at least one byte). -/
theorem correct (h : Real q) (hf : p.family=.sha2) (hn : p.n=q.n) (hw : p.m=z.want)
    (e : Env q z s.mem) (pool : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.entry) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(q.frame-8)))
    (rg : initialRegs z s) (len0 : s.mem.readLE (z.sp+q.frame) 8=z.len)
    (ra : s.mem.readLE (z.sp+q.frame-8) 8=ret) (hr : ret<2^47) :
    Complete q z s s ret (Spec.Hmsg p z.r z.pk z.root z.msg) := by
  have eq : Spec.Hmsg p z.r z.pk z.root z.msg=z.hash q := by
    rw [Spec.Hmsg,hf,hn,hw]
    rcases h with rfl|rfl|rfl <;> rfl
  rw [eq]
  exact completes h e pool pc h4 rg len0 ra hr


end Sha.Message
end HarnessX86.Process
