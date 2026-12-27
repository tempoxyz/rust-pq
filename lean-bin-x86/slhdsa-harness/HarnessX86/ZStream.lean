import HarnessX86.ZFixed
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

theorem Front.absorb (c : Front v) (e : SignF.Space v.s sp s.mem)
    (rd : s.mem.accessible v.nonce v.n false) (pc : s.rip=BitVec.ofNat 64 v.first)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h0 : s.regs 0=0) (h12 : s.regs 12=0)
    (h14 : s.regs 14=BitVec.ofNat 64 a) (h3 : s.regs 3=BitVec.ofNat 64 len)
    (a0 : a+len≤bssEnd) (pos : 0<len) (hr : s.mem.accessible a len false)
    (zero : s.mem.readLE (sp+v.acc+200) 8=0) :
    ReachesRet image (BitVec.ofNat 64 v.clone) s fun t =>
      Keep s t ∧ MemFrame s.mem t.mem (rateAreas sp v.acc) ∧
      t.mem.readLE (sp+v.acc+200) 8<136 ∧
      sponge t.mem (sp+v.acc)=(PrfMsg.fixed v sp s.mem++outBytes s.mem a len).foldl
        Spec.Keccak.feed (sponge s.mem (sp+v.acc)) := by
  have := c.layout.sizes
  have := c.layout.key
  have := e.lo
  have := e.hi
  have : 0x230000≤bssEnd ∧ bssEnd<2^47 := by decide
  refine bind (c.fixed e rd pc h4 h0 h12 zero) ?_
  rintro t tp rt ⟨k,t0,ft,ps,feed⟩
  refine chain (c.start t sp len tp (k.1.trans h4) (k.2.1.trans h3) pos (by omega)) ?_
  rintro u up ⟨u4,u3,u5,u13,u14,u0,ui,buf,mu⟩
  have ku : Keep s u := k.trans ⟨u4,u3,u5,u13,u14⟩
  have fu : MemFrame s.mem u.mem [(sp+v.acc,sp+v.acc+208)] := by rw [mu];exact ft
  have g := e.tables.frame fu (by rw [mu,rt]) (by simp;omega)
  refine ((c.code len).run u sp a pos up (ku.1.trans h4) (ku.2.2.2.2.trans h14) ui buf
    (fun _ => ku.2.1.trans h3) (by simp only [mu,ps,u0,t0])
    (by simp only [mu,ps];omega) (by omega) (by dsimp only [Z.source];omega)
    (by dsimp only [Z.source];omega) (by simp [rateAreas];omega)
    (by rw [fu.accessible];exact e.wr (by omega) (by dsimp only [Z.source];omega))
    (by rw [fu.accessible];exact hr) g).mono ?_
  rintro w ⟨kw,fw,hp,res⟩
  refine ⟨ku.trans (keep kw),fu.trans fw (fun _ _ h => ⟨h.2,h⟩),hp,?_⟩
  simp only [Nat.add_zero] at res
  rw [res,bytes_frame fu _ _ (by simp;omega),mu,feed,List.foldl_append]

end PrfMsg
end HarnessX86.Process
