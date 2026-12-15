import HarnessX86.MHOutput
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 750000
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

variable {s0 : State}

def Tail (q : Config) :=
  ∀ (s0 s : State) (z : Args) (ptr : Nat), s.rip=BitVec.ofNat 64 q.done →
    sinkRegs q z s ptr → slots s0 s.mem (z.sp+312) Mgf.pushes →
    z.sp+368≤2^47 → s.mem.accessible (z.sp+312) 48 true →
    ReachesRet image 0x2127d0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp+360) ∧ t.regs 7=BitVec.ofNat 64 z.d ∧
      t.regs 6=BitVec.ofNat 64 ptr ∧ t.regs 2=BitVec.ofNat 64 q.outer ∧
      t.regs 1=BitVec.ofNat 64 z.want ∧ saved s0 t ∧ t.mem=s.mem

local macro "mh_tail " q:term : tactic => `(tactic| (
  rintro s0 s z ptr pc ⟨h4,h12,h15,gh⟩ h hi hw
  obtain ⟨h7,h1⟩ := gh rfl
  have g3 := h 0 3 rfl
  have g12 := h 1 12 rfl
  have g13 := h 2 13 rfl
  have g14 := h 3 14 rfl
  have g15 := h 4 15 rfl
  have g5 := h 5 5 rfl
  simp [Nat.add_assoc,$q:term] at g3 g12 g13 g14 g15 g5 pc h15
  janus64_run until [0x2127d0]
  all_goals
    simp [saved,setRegF,Config.outer,Config.wide,Stream.width,$q:term,h7,h1] <;> bv_omega))

theorem tail24 : Tail c24 := by mh_tail c24
theorem tail32 : Tail c32 := by mh_tail c32

def effect (q : Config) (z : Args) := (z.d,z.d+24)::changes q z
def Complete (q : Config) (z : Args) (s0 s : State) (ret : Nat) (value : Bytes) :=
  ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
    t.regs 4=BitVec.ofNat 64 (z.sp+q.frame) ∧ saved s0 t ∧ MemFrame s.mem t.mem (effect q z) ∧
      ∃ last, z.origin≤last ∧ last+z.want≤z.origin+6144 ∧ Pool t.mem (last+z.want) ∧
        Vec t.mem z.d (Arena.base+last) z.want (last+z.want) value

theorem wideTail (w : Wide q) (e : Env q z s.mem) (pc : s.rip=BitVec.ofNat 64 q.done)
    (b : Book q z s0 s.mem) (g : sinkRegs q z s (Arena.base+off)) (o : z.origin≤off)
    (cost : off+q.outer≤z.origin+2048) (p : Pool s.mem (off+q.outer))
    (val0 : outBytes s.mem (Arena.base+off) q.outer=z.outer q)
    (ra : s0.mem.readLE (z.sp+q.frame-8) 8=ret) (hr : ret<2^47) :
    Complete q z s0 s ret (z.hash q) := by
  have hi := e.top
  have lo := e.space.low
  have d := e.dst
  have room := e.room
  have ou := w.real.layout.outer
  have al := e.space.align
  have code : q.frame=368 ∧ q.save=312 ∧ q.wide=true ∧ Tail q := by
    rcases w with rfl|rfl;exact ⟨rfl,rfl,rfl,tail24⟩;exact ⟨rfl,rfl,rfl,tail32⟩
  obtain ⟨fr,sl,wi,fn⟩ := code
  refine chain (fn s0 s z _ pc g (by rw [← sl];exact b.slots0) (by omega)
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,gt,mt⟩
  have et : Scratch.Space (z.sp+176) 192 t.mem := by
    rw [mt]
    exact ⟨by omega,by omega,by omega,e.wr (by omega) (by omega),e.space.rom⟩
  have bk : t.mem.readLE (z.sp+176+184) 8=ret := by
    rw [mt,show z.sp+176+184=z.sp+q.frame-8 by omega,b.ra,ra]
  refine (Mgf.shared64 (xs:=z.outer q) t (z.sp+176) z.d (Arena.base+off) q.outer (off+q.outer) z.want ret tp t4 t7 t6 t2 t1
    et (by rw [mt];exact p) ⟨by omega,by omega,ou.1,ou.2,by omega⟩ (by rw [mt];exact val0)
    e.want.1 e.want.2 (by omega) e.end0 (by rw [mt];exact e.write) bk hr).mono ?_
  rintro u ⟨u4,gu,fu,last,lb,ub,pu,vu⟩
  rw [mt] at fu
  refine ⟨?_,gt.trans gu,fu.mono ?_,last,by omega,by omega,pu,?_⟩
  · rw [u4,fr];rfl
  · simp [effect,changes,Mgf.effect,Mgf.lowSize,fr];intros;omega
  · unfold Args.hash;rw [wi];exact vu


end Sha.Message
end HarnessX86.Process
