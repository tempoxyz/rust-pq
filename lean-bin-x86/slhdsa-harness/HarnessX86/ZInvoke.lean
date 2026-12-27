import HarnessX86.ZHash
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

variable {caller : State}

def invoked (v : Z) (sp off : Nat) :=
  [(sp-4096,sp),(sp+v.s.ho,sp+v.s.ho+24),(Arena.base+off,cursor+8)]

theorem callZone (l : Layout v) (f : MemFrame m m1 (invoked v sp off)) :
    MemFrame m m1 (SignHT.used v.h sp off) := by
  have h := l.stack
  unfold Z.s at h
  exact f.mono (by simp [SignHT.used,invoked,Z.s];intros;omega)

def fullDigest (v : Z) (p : Spec.Params) (m : Memory) (a len : Nat) :=
  Spec.Hmsg p (random v p m a len) (outBytes m v.pub v.n)
    (outBytes m v.root v.n) (outBytes m a len)

theorem Engine.request (c : Engine v) (pr : Verify.Profile v.s.v p)
    (e : SignF.Space v.s sp s.mem) (g : Shared s.mem off) (rd : s.mem.accessible inputBase inputSize false)
    (q : Verify.Params s.mem par p) (pc : s.rip=BitVec.ofNat 64 v.preHash)
    (h : Result v p caller s sp par out a len ra) (bot : Arena.base≤a)
    (top : a+len≤Arena.base+off) (pos : 0<len) (bg : off+p.m≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.hm) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-16) ∧ t.regs 5=s.regs 5 ∧ t.regs 12=BitVec.ofNat 64 par ∧
      MemFrame s.mem t.mem (invoked v sp off) ∧ Pool t.mem (off+p.m) ∧
      Vec t.mem (sp+v.s.ho) (Arena.base+off) p.m (off+p.m) (fullDigest v p caller.mem a len) := by
  have lo := e.lo
  have := q.top
  have := Append.consts
  have aa : 0x200000+0x27db0≤bssEnd := by decide
  have l := c.front.layout
  have := l.input
  have := l.stack
  have hb : v.pub+v.n≤bssEnd ∧ v.root+v.n≤bssEnd := by unfold Z.pub Z.root;omega
  refine bind (c.call s sp par a len p.m pc h.stack h.reg h.text (by omega) e.hi (by omega)
    (by omega) (e.wr (by omega) (by omega)) q.read h.parameters q.digest) ?_
  rintro t tp rt ⟨r,t5,mt⟩
  have ft : MemFrame s.mem t.mem [(sp-24,sp)] := by
    rw [mt]
    iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  have et := e.pass ft rt (by simp;omega)
  have gt := g.pass ft rt (by simp;omega) (by simp;omega)
  have small := l.addresses.2.2
  have eq : digest v p t.mem sp a len=fullDigest v p caller.mem a len := by
    have f := h.frame.trans ft (rs'':=openArea v sp) (by simp [openArea];intros;omega)
    rw [digest,fullDigest,bytes_frame ft _ _ (by simp <;> omega),h.rand,
      bytes_frame f _ _ (by simp [openArea];omega),bytes_frame f _ _ (by simp [openArea];omega),
      bytes_frame f _ _ (by simp [openArea];omega)]
  refine (c.invoke pr et gt (by rw [ft.accessible];exact rd) tp r
    (by rw [mt,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) bot top pos bg).mono ?_
  rintro u ⟨u4,k,pool,vec,fu⟩
  rw [eq] at vec
  rw [show sp-512+496=sp-16 by omega] at u4
  exact ⟨u4,k.r5.trans t5,k.r12.trans r.2.1,ft.trans fu
    (by simp [invoked,HMsg.writes];intros;omega),pool,vec⟩

end PrfMsg
end HarnessX86.Process
