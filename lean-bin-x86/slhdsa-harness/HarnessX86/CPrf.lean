import HarnessX86.CBook
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

structure Pre (r : C) : Prop where
  layout : LayoutW r
  chain : Code r
  front : ∃ pc, Front r pc ∧ Launch r pc
  select : Select r
  spin : Spin r
  hash : Node.Code r.v.node
  append : Append.Code r.v.chain

theorem pre16 : Pre c16 :=
  ⟨outer16,code16,⟨_,head16,launch16⟩,select16,spin16,Node.code16,Append.codeChain16⟩
theorem pre24 : Pre c24 :=
  ⟨outer24,code24,⟨_,head24,launch24⟩,select24,spin24,Node.code24,Append.codeChain24⟩
theorem pre32 : Pre c32 :=
  ⟨outer32,code32,⟨_,head32,launch32⟩,select32,spin32,Node.code32,Append.codeChain32⟩

theorem subHead (b : MemFrame m m1 (headArea r sp)) : MemFrame m m1 (one r sp) :=
  b.mono (by simp [headArea,prfArea,one,work,scratch,ab] <;> intros <;> omega)
theorem subLog (b : MemFrame m m1 (logArea r sp)) : MemFrame m m1 (one r sp) :=
  b.mono (by simp [logArea,one,work,scratch,ab] <;> intros <;> omega)
theorem subOne (b : MemFrame m m1 (one r sp)) : MemFrame m m1 (area r sp origin) :=
  b.mono (by simp [area])

def secret (z : Args) (p : Spec.Params) (sk pk : Bytes) (i : Nat) :=
  Spec.PRF p pk sk {Spec.wotsSkAdrs z.forW.addr with word2 := i}

def fixed (r : C) (z : Args) (s : State) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs r.ar=BitVec.ofNat 64 (z.sp+r.aa)

theorem Pre.prf (c : Pre r) (fam : p.family=.shake) (w : p.n=r.n)
    (e : Env r z s.mem origin dp ds pk sk) (pc : s.rip=BitVec.ofNat 64 r.row)
    (u : Row r z s i) (h6 : s.regs 6=BitVec.ofNat 64 len) (il : i<256) (ln : len<2^47) :
    ReachesRet image (BitVec.ofNat 64 r.derive) s fun t =>
      kept s t ∧ fixed r z t ∧ t.regs r.tag=BitVec.ofNat 64 i ∧ t.regs r.clearReg=0 ∧
      t.mem.readLE (z.sp+r.v.chain.lk) 8=len ∧ MemFrame s.mem t.mem (headArea r z.sp) ∧
      outBytes t.mem (z.sp+r.x) r.n = secret z p sk pk i := by
  have m := c.layout
  have l := c.chain.layout
  have := l.width
  have := l.slots
  have := l.between
  have := l.above
  have := m.main.slots
  have := e.space.lo
  have := e.space.hi
  have := m.high
  have := m.main.width.2.1
  have : 0x230000 ≤ bssEnd := by decide
  obtain ⟨mid,b,a⟩ := c.front
  refine bind (b s z i len pc u h6 il ln e.space.hi (e.space.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨row,k3,zero,t0,mt⟩
  have ft : MemFrame s.mem t.mem (headArea r z.sp) := by
    rw [mt];apply memFrame_write_in _ _ _ _ (by simp [headArea,prfArea] <;> intros <;> omega)
    exact MemFrame.refl _ _
  have et := e.pass m (subOne (subHead ft)) rt
  refine bind (a t z i tp row t0 il e.layer e.kp e.tree (by omega) e.space.hi
    (et.space.wr (by omega) (by omega)) et.book.leaf) ?_
  rintro v vp rv ⟨v4,v7,v6,v2,v1,kv,mv⟩
  have fv : MemFrame t.mem v.mem (prfArea r z.sp) := by
    rw [mv]
    exact (W.prfAddr_frame ..).trans (memFrame_writeLE' ..) (by simp [prfArea];intros;omega)
  have fv1 : MemFrame t.mem v.mem (headArea r z.sp) := fv.mono (by simp [headArea])
  have ev := et.pass m (subOne (subHead fv1)) rv
  obtain ⟨n,q⟩ := c.hash.layout.one
  have wn : r.v.node.one.n=r.n := by omega
  have ret : v.mem.readLE (z.sp-8) 8 = r.derive := by rw [mv,readLE_writeLE_self];omega
  refine (c.hash.one.call wn v z.sp (z.sp+r.x) (z.sp+r.v.pk) (z.sp+r.aa) (z.sp+r.v.sk)
    (z.sp+r.v.sk) r.derive vp v4 v7 v6 v2 v1 (by simp [q]) ret m.high (by omega) e.space.al
    (by omega) (by omega) (ev.space.wr (by omega) (by omega)) (ev.space.wr (by omega) (by omega))
    ev.space.tables ⟨by omega,.inr (by omega),ev.space.rd (by omega) (by omega)⟩
    ⟨by omega,.inr (by omega),ev.space.rd (by omega) (by omega)⟩
    ⟨by omega,.inr (by omega),ev.space.rd (by omega) (by omega)⟩
    ⟨by omega,.inr (by omega),ev.space.rd (by omega) (by omega)⟩).mono ?_
  rintro a ⟨a4,ka,fa,va⟩
  have sv := kv.trans ka
  obtain ⟨ar,tag,cl⟩ := m.hold _ _ sv
  have g : MemFrame t.mem a.mem (prfArea r z.sp) :=
    fv.trans fa (by simp [prfArea];intros;omega)
  refine ⟨⟨sv.r3.trans k3,sv.r15.trans (row.2.2.1.trans u.2.2.1.symm)⟩,
    ⟨a4,ar.trans row.2.1⟩,tag.trans row.2.2.2.1,cl.trans zero,?_,
    ft.trans g (by simp [headArea,prfArea] <;> intros <;> omega),?_⟩
  · rw [g.readLE _ _ (m.ranges _).2.2.1,mt,readLE_writeLE_self];omega
  · have ad : adrs v.mem (z.sp+r.aa) = {Spec.wotsSkAdrs z.forW.addr with word2 := i} := by
      rw [mv,adrs_frame (memFrame_writeLE' _ _ _ _) _ (by simp;omega),
        W.prfAddr_eq _ _ _ _ il e.layer e.kp e.tree]
    rw [va,Hash.message,ad,Hash.extra,q,ite_eq_right (by decide : false≠true),wn,ev.book.sk,ev.book.pk]
    simp only [secret,Spec.PRF,fam,w]

end SignChain
end HarnessX86.Process
