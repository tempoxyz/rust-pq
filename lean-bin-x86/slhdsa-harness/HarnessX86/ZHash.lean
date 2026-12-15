import HarnessX86.ZCall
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

structure Engine (v : Z) : Prop extends Code v where
  call : Call v
  hash : HMsg.Code v.s.v.h
  equal : v.s.v.n=v.n
  protectedData : v.s.r+v.n≤v.s.ho ∧ v.s.sk+v.n≤v.s.ho ∧ v.s.par+8≤v.s.ho ∧ v.s.out+8≤v.s.ho

theorem engine16 : Engine z16 := ⟨code16,call16,HMsg.code16,rfl,by decide⟩
theorem engine24 : Engine z24 := ⟨code24,call24,HMsg.code24,rfl,by decide⟩
theorem engine32 : Engine z32 := ⟨code32,call32,HMsg.code32,rfl,by decide⟩

def digest (v : Z) (p : Spec.Params) (m : Memory) (sp a len : Nat) :=
  Spec.Hmsg p (outBytes m (sp+v.s.r) v.n) (outBytes m v.pub v.n) (outBytes m v.root v.n)
    (outBytes m a len)

theorem Engine.invoke (c : Engine v) (pr : Verify.Profile v.s.v p)
    (e : SignF.Space v.s sp s.mem) (g : Shared s.mem off)
    (rd : s.mem.accessible inputBase inputSize false) (pc : s.rip=BitVec.ofNat 64 v.s.v.h.pc)
    (h : args v s sp par a p.m) (ml : s.mem.readLE (sp-16) 8=len) (hr : s.mem.readLE (sp-24) 8=v.hm)
    (bot : Arena.base≤a) (top : a+len≤Arena.base+off) (pos : 0<len) (bg : off+p.m≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.hm) s fun t =>
      HMsg.Result s t (sp-512) (sp+v.s.ho) off p.m (digest v p s.mem sp a len) := by
  have l := c.front.layout
  have lo := e.lo
  have hi := e.hi
  have al := e.al
  have := l.stack
  have := l.addresses
  have := l.input
  have := Append.consts
  have hp : inputBase≤v.pub ∧ v.pub+v.n≤bssEnd ∧ inputBase≤v.root ∧ v.root+v.n≤bssEnd := by
    simp [Z.pub,Z.root,Verify.seed] <;> unfold Verify.seed at * <;> omega
  have space : HMsg.Space s.mem (sp-512) := ⟨by omega,by omega,by omega,e.wr (by omega) (by omega)⟩
  have sz := pr.digest.1
  have w := pr.width.trans c.equal
  have hz := c.hash.correct p pr.family (w.trans l.sizes.2.2.2.2) sz s (sp-512) (sp+v.s.ho) off
    (sp+v.s.r) v.pub v.root a len v.hm space g
  rw [w] at hz
  obtain ⟨h4,_,h7,h6,h2,h1,h8,h9⟩ := h
  have sh : sp-512+488=sp-24 := by omega
  have mh : sp-512+496=sp-16 := by omega
  refine hz ?_ ?_ ?_ ?_ pc (by rw [sh];exact h4) h7 h6 h2 h1 h8 h9 (by rw [mh];exact ml)
    pos (by omega) (by omega) (by omega) (e.wr (by omega) (by omega)) bg l.addresses.2.2
    (by rw [sh];exact hr)
  · exact ⟨by omega,.inr (by omega),e.rd (by omega) (by omega)⟩
  · exact ⟨by omega,.inl (by omega),accessible_mono _ rd hp.1 hp.2.1⟩
  · exact ⟨by omega,.inl (by omega),accessible_mono _ rd hp.2.2.1 hp.2.2.2⟩
  · exact ⟨by omega,.inl (by omega),g.pool.rd bot (by omega)⟩

end PrfMsg
end HarnessX86.Process
