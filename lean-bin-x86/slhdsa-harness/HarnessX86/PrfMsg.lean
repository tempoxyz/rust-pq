import HarnessX86.ZEnv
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

structure Code (v : Z) : Prop where
  enter : Enter v
  front : Front v
  back : Back v

theorem code16 : Code z16 := ⟨enter16,front16,back16⟩
theorem code24 : Code z24 := ⟨enter24,front24,back24⟩
theorem code32 : Code z32 := ⟨enter32,front32,back32⟩

def random (v : Z) (p : Spec.Params) (m : Memory) (a len : Nat) :=
  Spec.PRFmsg p (outBytes m (Verify.seed+v.n) v.n) (outBytes m v.nonce v.n) (outBytes m a len)

structure Result (v : Z) (p : Spec.Params) (s t : State) (sp par out a len ra : Nat) : Prop where
  stack : t.regs 4=BitVec.ofNat 64 sp
  reg : t.regs 3=BitVec.ofNat 64 len
  text : t.regs 14=BitVec.ofNat 64 a
  dst : Destination v sp out t
  parameters : t.mem.readLE (sp+v.s.par) 8=par
  key : outBytes t.mem (sp+v.s.sk) v.n=outBytes s.mem Verify.seed v.n
  rand : outBytes t.mem (sp+v.s.r) v.n=random v p s.mem a len
  trailer : SignHT.Trailer v.h sp out ra s t.mem
  frame : MemFrame s.mem t.mem (openArea v sp)

/-- The SHAKE PRF_msg across an arbitrary number of full rate blocks.
This consumes the whole nonempty external-domain encoding, not just M. -/
theorem Code.correct (b : Code v) (family : p.family=.shake) (hw : p.n=v.n)
    (e : Room v sp out ra s.mem) (parB : par<2^47)
    (pc : s.rip=BitVec.ofNat 64 v.s.entry) (h : Entry v s sp par out a len)
    (pos : 0<len) (top : a+len≤bssEnd) (rd : s.mem.accessible a len false) :
    ReachesRet image (BitVec.ofNat 64 v.preHash) s (fun t => Result v p s t sp par out a len ra) := by
  have l := b.back.layout
  have := l.input
  have := l.stack
  have := e.space.lo
  have := e.high
  have := e.low
  have nc : v.nonce+v.n≤bssEnd := by unfold Z.nonce;omega
  have : 0x230000≤bssEnd := by decide
  refine bind (b.enter s sp out par pc h.stack h.dest h.params e.space.lo e.space.al
    (by omega) (by omega) parB (accessible_mono _ e.stack (by omega) (by omega)) e.input) ?_
  rintro t tp rt ⟨t4,t3,t14,to0,t0,t12,mt⟩
  have q := fresh l b.back.gaps e.space.lo parB (by omega : out<2^47) mt
  have ft := q.frame
  have et := e.space.pass ft rt (by simp [openArea];omega)
  refine bind (b.front.absorb et (by rw [ft.accessible];exact e.prfInput l) tp t4 t0 t12
    (t14.trans h.data) (t3.trans h.size) top pos (by rw [ft.accessible];exact rd) q.pos) ?_
  rintro u up ru ⟨k,fu,j,du⟩
  have eu := et.pass fu ru (by simp [rateAreas];omega)
  have dest : v.n=24 → u.mem.readLE (sp+v.s.out) 8=out := by
    have gap := (b.back.gaps.stable sp).2.2.2.2
    simp [area] at gap
    exact fun h => (fu.readLE _ _ (by simp [rateAreas];omega)).trans (q.output h)
  refine (b.back.run eu up (k.1.trans t4) (to0.pass b.back.gaps k) (by omega) dest j).mono ?_
  rintro w ⟨w4,w3,w14,fw,ow,val⟩
  have g := openMore fu fw
  have le := contained l g
  have f := ft.trans le (rs'':=openArea v sp) (by simp [openArea];intros;omega)
  obtain ⟨pa,sk⟩ := remains b.back sp
  refine ⟨w4,w3.trans (k.2.1.trans (t3.trans h.size)),w14.trans (k.2.2.2.2.trans (t14.trans h.data)),ow,
    (g.readLE _ _ pa).trans q.words,(bytes_frame g _ _ sk).trans q.key,?_,
    e.trailer f (q.saves.frame le (by simp [Serialize.pushes])),f⟩
  rw [val,du,q.state,fixed,q.prf,bytes_frame ft _ _ (by simp [openArea];omega),
    bytes_frame ft _ _ (by simp [openArea];omega)]
  simp only [random,Spec.PRFmsg,family,hw,Spec.shake256]

end PrfMsg
end HarnessX86.Process
