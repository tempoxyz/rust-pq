import HarnessX86.ZSwitch
import HarnessX86.ZFeed16
import HarnessX86.ZFeed24
import HarnessX86.ZFeed32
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

def Keep (s t : State) := t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧
  t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧ t.regs 14=s.regs 14

theorem Keep.trans (h : Keep s t) (k : Keep t u) : Keep s u :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,k.2.2.1.trans h.2.2.1,k.2.2.2.1.trans h.2.2.2.1,
    k.2.2.2.2.trans h.2.2.2.2⟩

theorem keep (h : Stream.Keep 12 s t) : Keep s t :=
  ⟨h 4 (by decide) (by decide),h 3 (by decide) (by decide),h 5 (by decide) (by decide),
    h 13 (by decide) (by decide),h 14 (by decide) (by decide)⟩

structure Front (v : Z) : Prop where
  layout : Layout v
  key : Body v.secret
  latch : Latch v.secret
  switch : Switch v
  step : Step v
  start : StartMsg v
  code : ∀ n, Stream.Code (v.source n) 15 v.reset true

theorem front16 : Front z16 :=
  ⟨layout16,key16_body,key16_latch,switch16,step16,start16,msg16⟩
theorem front24 : Front z24 :=
  ⟨layout24,key24_body,key24_latch,switch24,step24,start24,msg24⟩
theorem front32 : Front z32 :=
  ⟨layout32,key32_body,key32_latch,switch32,step32,start32,msg32⟩

def fixed (v : Z) (sp : Nat) (m : Memory) :=
  outBytes m (sp+v.key) v.n ++ outBytes m v.nonce v.n

theorem Front.fixed (c : Front v) (e : SignF.Space v.s sp s.mem)
    (rd : s.mem.accessible v.nonce v.n false) (pc : s.rip=BitVec.ofNat 64 v.first)
    (h4 : s.regs 4=BitVec.ofNat 64 sp) (h0 : s.regs 0=0) (h12 : s.regs 12=0)
    (zero : s.mem.readLE (sp+v.acc+200) 8=0) :
    ReachesRet image (BitVec.ofNat 64 v.negEnd) s fun t =>
      Keep s t ∧ t.regs 0=BitVec.ofNat 64 (v.n+v.n) ∧
      MemFrame s.mem t.mem [(sp+v.acc,sp+v.acc+208)] ∧
      t.mem.readLE (sp+v.acc+200) 8=v.n+v.n ∧
      sponge t.mem (sp+v.acc)=(PrfMsg.fixed v sp s.mem).foldl Spec.Keccak.feed (sponge s.mem (sp+v.acc)) := by
  have := c.layout.sizes
  have := c.layout.key
  have := e.lo
  have := e.hi
  have top : sp+v.acc+208≤2^47 := by omega
  have nn : v.nonce+v.n≤bssEnd := by have := c.layout.input;unfold Z.nonce;omega
  refine chain (shortLoop v.secret c.key c.latch (by simp) (by simp) (by simp) (by simp;omega)
    s sp sp 0 pc h4 h4 h12 h0 (by dsimp [Z.secret];omega) top
    (by dsimp [Z.secret];omega) (.inl (by dsimp [Z.secret];omega))
    (e.wr (by omega) (by dsimp [Z.secret];omega)) (e.rd (by omega) (by dsimp [Z.secret];omega)) zero) ?_
  rintro t tp ⟨t0,_,kt,ft,ps,feed⟩
  have a : Keep s t := keep (Stream.keepOfHeld kt)
  refine chain (c.switch t sp tp (a.1.trans h4)) ?_
  rintro u up ⟨u4,u3,u5,u13,u14,u0,ui,mu⟩
  have b : Keep t u := ⟨u4,u3,u5,u13,u14⟩
  simp only [Nat.zero_add] at ft ps t0 feed
  refine (c.step.loop c.layout sp (by omega) top v.n u 0 v.n (Nat.zero_add _) (by omega)
    (by rw [ite_eq_right (by omega : 0≠v.n)];exact up) (u4.trans (a.1.trans h4)) ui (u0.trans t0)
    (by rw [mu,ft.accessible];exact e.wr (by omega) (by omega)) (by rw [mu,ft.accessible];exact rd)
    (by rw [mu,ps])).mono ?_
  rintro w ⟨w0,kw,fw,wp,g⟩
  rw [mu] at fw g
  refine ⟨(a.trans b).trans (keep (Stream.keepOfHeld kw)),w0,ft.trans fw (fun _ _ h => ⟨h,h⟩),wp,?_⟩
  rw [g,Nat.add_zero,bytes_frame ft _ _ (by simp;omega),feed,PrfMsg.fixed,List.foldl_append]

end PrfMsg
end HarnessX86.Process
