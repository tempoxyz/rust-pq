import HarnessX86.VRecord
import HarnessX86.VArgs
import HarnessX86.VProfiles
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

variable {par pm cp : Nat}

structure Engine (v : V) (p : Spec.Params) : Prop where
  code : Decode v p
  layout : FrontShape v
  entry : Enter v p.a p.k p.hp p.d
  size : CheckLen v p.a p.k p.hp p.d
  root : Transfer v
  feed : Feed v
  hash : HMsg.Code v.h
  keep : ∀ {s t : State} {par a k hp d : Nat},
    aligned v s par a k hp d → saved s t → aligned v t par a k hp d
  keepMore : ∀ {s t : State} {par w fs a : Nat},
    initially v s par w fs a → saved s t → initially v t par w fs a

theorem keep16 {par a k hp d : Nat} (q : aligned v16 s par a k hp d) (h : saved s t) :
    aligned v16 t par a k hp d := by
  obtain ⟨b,r,y,x,f,w⟩ := q
  exact ⟨h.r3.trans b,h.r5.trans r,h.r14.trans y,h.r13.trans x,h.r12.trans f,h.r15.trans w⟩

theorem keepMore16 {par w fs a : Nat} (q : initially v16 s par w fs a) (h : saved s t) :
    initially v16 t par w fs a :=
  ⟨h.r5.trans q.1,h.r13.trans q.2.1,h.r15.trans q.2.2.1,h.r14.trans q.2.2.2⟩

theorem keep24 {par a k hp d : Nat} (q : aligned v24 s par a k hp d) (h : saved s t) :
    aligned v24 t par a k hp d := by
  obtain ⟨b,r,y,x,f,w⟩ := q
  exact ⟨h.r5.trans b,h.r3.trans r,h.r14.trans y,h.r13.trans x,h.r12.trans f,h.r15.trans w⟩

theorem keepMore24 {par w fs a : Nat} (q : initially v24 s par w fs a) (h : saved s t) :
    initially v24 t par w fs a :=
  ⟨h.r3.trans q.1,h.r13.trans q.2.1,h.r15.trans q.2.2.1,h.r14.trans q.2.2.2⟩

theorem keep32 {par a k hp d : Nat} (q : aligned v32 s par a k hp d) (h : saved s t) :
    aligned v32 t par a k hp d := by
  obtain ⟨b,r,y,x,f,w⟩ := q
  exact ⟨h.r14.trans b,h.r12.trans r,h.r13.trans y,h.r3.trans x,h.r5.trans f,h.r15.trans w⟩

theorem keepMore32 {par w fs a : Nat} (q : initially v32 s par w fs a) (h : saved s t) :
    initially v32 t par w fs a :=
  ⟨h.r12.trans q.1,h.r3.trans q.2.1,h.r15.trans q.2.2.1,h.r13.trans q.2.2.2⟩

theorem engine16s : Engine v16 Spec.shake_128s :=
  ⟨decode16s,frontShape16,enter16s,check16s,transfer16,feed16,HMsg.code16,keep16,keepMore16⟩
theorem engine16f : Engine v16 Spec.shake_128f :=
  ⟨decode16f,frontShape16,enter16f,check16f,transfer16,feed16,HMsg.code16,keep16,keepMore16⟩
theorem engine24s : Engine v24 Spec.shake_192s :=
  ⟨decode24s,frontShape24,enter24s,check24s,transfer24,feed24,HMsg.code24,keep24,keepMore24⟩
theorem engine24f : Engine v24 Spec.shake_192f :=
  ⟨decode24f,frontShape24,enter24f,check24f,transfer24,feed24,HMsg.code24,keep24,keepMore24⟩
theorem engine32s : Engine v32 Spec.shake_256s :=
  ⟨decode32s,frontShape32,enter32s,check32s,transfer32,feed32,HMsg.code32,keep32,keepMore32⟩
theorem engine32f : Engine v32 Spec.shake_256f :=
  ⟨decode32f,frontShape32,enter32f,check32f,transfer32,feed32,HMsg.code32,keep32,keepMore32⟩

/-- The wire parser supplies both slice pointers. Either length may be zero. -/
structure Slices (m : Memory) (pm cp : Nat) (msg ctx : Bytes) : Prop where
  msgLo : inputBase ≤ pm
  msgHi : pm+msg.length ≤ bssEnd
  ctxLo : inputBase ≤ cp
  ctxHi : cp+ctx.length ≤ bssEnd
  short : ctx.length < 256
  data : outBytes m pm msg.length = msg
  context : outBytes m cp ctx.length = ctx

structure InContext (v : V) (p : Spec.Params) (sp par : Nat) (s : State) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 sp
  kept : aligned v s par p.a p.k p.hp p.d
  data : ParamsOnStack v s sp p.hp p.k p.d p.sigBytes

theorem contextWide {next : Nat} (lo : bssEnd+2048 ≤ sp) (b : FrontShape v) (hn : next ≤ limit)
    (f : MemFrame m m1 (Context.writes (sp-96) (sp+v.co) 0 next)) :
    MemFrame m m1 (privateUse v sp) := by
  have := b.bounds
  have : Arena.base+limit = cursor := rfl
  exact f.mono (by simp [Context.writes,Context.work,privateUse];intros;omega)

theorem Engine.context (c : Engine v p) (e : Area v sp s.mem) (pool : Shared s.mem 0)
    (q : Params s.mem par p) (sl : Slices s.mem pm cp msg ctx)
    (pc : s.rip = BitVec.ofNat 64 v.pc) (h : Start v s sp par pm msg.length cp ctx.length p.sigBytes) :
    ReachesRet image (BitVec.ofNat 64 v.ct) s fun t =>
      InContext v p sp par t ∧ stored v sp s t.mem ∧ MemFrame s.mem t.mem (during v sp) ∧
      ∃ ptr cap off, off ≤ msg.length+2048 ∧ 0 < cap ∧ Shared t.mem off ∧
        Vec t.mem (sp+v.co) ptr cap off (Spec.withContext msg ctx) := by
  have g := c.code.branch.tail.route.layout
  have pr := c.code.pr
  have lo := e.lo
  have hi := e.hi
  have parBound := q.top
  have low : 0x2034ec ≤ bssEnd := by decide
  have fr : v.frame=v.save+56 := rfl
  have bounds := c.layout.bounds
  rw [← pr.size] at h
  have fixed := q.fixed
  rw [pr.width] at fixed
  refine bind (c.entry s sp par pm msg.length cp ctx.length pc h fixed (by omega) hi
    (e.wr (by omega) (by omega)) (by omega) q.read) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,t1,t8,k,mt⟩
  rw [pr.size] at mt
  obtain ⟨ft,st,ps,ra⟩ := recordFacts pr g c.layout lo mt
  have fw := earlyWide ft
  have te := e.during fw rt
  have tg := earlySafe lo ft rt pool
  have mm := sl.msgLo
  have mh := sl.msgHi
  have ml : msg.length ≤ inputSize := by unfold bssEnd at mh;omega
  have space : 0+msg.length+2048 ≤ limit := by unfold limit;unfold inputSize at ml;omega
  have eq : sp-96+88 = sp-8 := by omega
  refine bind (Context.correct t (sp-96) (sp+v.co) pm cp 0 v.ct msg ctx tp
    (by rw [eq];exact t4) t7 t6 t2 t1 t8 (by omega) (by omega) (by omega)
    (te.wr (by omega) (by omega)) (te.wr (by omega) (by omega)) te.input sl.ctxLo sl.ctxHi mm mh
    ((untouched lo sl.ctxLo sl.ctxHi fw).trans sl.context) ((untouched lo mm mh fw).trans sl.data)
    sl.short tg.pool space g.after.2.2.1 (by rw [eq];exact ra)) ?_
  rintro u up ru ⟨u4,sv,ptr,cap,off,_,ub,_,pos,pu,vu,fu⟩
  have fp := contextWide lo c.layout pu.free fu
  have fi := c.layout.subset fp
  obtain ⟨got,below,topAt,ip,_⟩ := bot
  rw [show sp-96+96=sp by omega] at u4
  exact ReachesRet.done up ⟨⟨u4,c.keep k sv,ps.pass c.layout lo fp⟩,stored.pass st fi lo,
    fw.trans (toDuring fi) (fun _ _ x => ⟨x,x⟩),ptr,cap,off,by omega,pos,
    tg.advance fi ru (by simp [internal];omega) pu,vu⟩

end Verify
end HarnessX86.Process
