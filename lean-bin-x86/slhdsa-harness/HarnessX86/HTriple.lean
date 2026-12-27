import HarnessX86.HSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

abbrev spongeOnly (sp : Nat) := [(sp+16,sp+16+208)]

theorem Slice.ok (h : Slice m sp a len) : sp+16+208 ≤ a ∨ a+len ≤ sp+16 := by
  have := h.apart
  omega

theorem takeField (l : ByteLoop) (b : Body l) (j : Latch l) (src idx n : Nat)
    (dst : l.dst = 16) (disp : l.disp = 0) (p : l.src = src) (q : l.idx = idx) (sn : l.len = n)
    (i4 : idx ≠ 4) (sl : 3 ≤ src) (di : src ≠ idx) (pos : 0 < n)
    (s : State) (sp a k : Nat) (e : Space s.mem sp) (x : Slice s.mem sp a n)
    (pc : s.rip = BitVec.ofNat 64 l.head) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (rs : s.regs src = BitVec.ofNat 64 a) (ri : s.regs idx = 0)
    (r0 : s.regs 0 = BitVec.ofNat 64 k) (hm : s.mem.readLE (sp+16+200) 8 = k)
    (bound : k+n < 136) :
    ReachesRet image (BitVec.ofNat 64 l.done) s fun t =>
      t.regs 0 = BitVec.ofNat 64 (k+n) ∧ held idx s t ∧
      MemFrame s.mem t.mem (spongeOnly sp) ∧ t.mem.readLE (sp+16+200) 8 = k+n ∧
      sponge t.mem (sp+16) = (outBytes s.mem a n).foldl Spec.Keccak.feed (sponge s.mem (sp+16)) := by
  have top := e.hi
  have go := shortLoop l b j (q ▸ i4) (p ▸ sl) (by rw [p,q];exact di) (sn ▸ pos) s sp a k pc r4
    (by rw [p];exact rs) (by rw [q];exact ri) r0 (by rw [sn];exact bound)
    (by rw [dst];omega) (by rw [disp,sn];exact x.top) (by rw [dst,disp,sn];exact x.ok)
    (by rw [dst];exact e.wr (by omega) (by omega)) (by rw [disp,sn];exact x.read)
    (by rw [dst];exact hm)
  rw [sn,q,dst,disp] at go
  exact go.mono fun _ h => ⟨h.1,h.2.2⟩

def three (m : Memory) (r seed root n : Nat) :=
  outBytes m r n ++ outBytes m seed n ++ outBytes m root n

theorem Front.triple (c : Front z) (s : State) (sp r seed root : Nat) (e : Space s.mem sp)
    (x : Slice s.mem sp r z.n) (y : Slice s.mem sp seed z.n) (w : Slice s.mem sp root z.n)
    (pc : s.rip = BitVec.ofNat 64 z.rnd.head)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h5 : s.regs 5 = BitVec.ofNat 64 r)
    (h13 : s.regs 13 = BitVec.ofNat 64 seed) (h12 : s.regs 12 = BitVec.ofNat 64 root)
    (h0 : s.regs 0 = 0) (h3 : s.regs 3 = 0) (hm : s.mem.readLE (sp+16+200) 8 = 0) :
    ReachesRet image (BitVec.ofNat 64 z.root.done) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.regs 15 = s.regs 15 ∧
      t.regs 0 = BitVec.ofNat 64 (0+z.n+z.n+z.n) ∧ MemFrame s.mem t.mem (spongeOnly sp) ∧
      t.mem.readLE (sp+16+200) 8 = 0+z.n+z.n+z.n ∧
      sponge t.mem (sp+16) = (three s.mem r seed root z.n).foldl Spec.Keccak.feed (sponge s.mem (sp+16)) := by
  obtain ⟨pos,b⟩ := c.small
  refine chain (takeField z.rnd c.r1 c.r2 5 3 z.n rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) pos s sp r 0 e x pc h4 h5 h3 h0 hm (by omega)) ?_
  rintro t tp ⟨t0,kt,ft,pt,et⟩
  have t4 := (kt 4 (by decide) (by decide)).trans h4
  refine chain (c.key t sp tp t4) ?_
  rintro u up ⟨u4,u13,u12,u15,u0,u5,mu⟩
  have fu : MemFrame s.mem u.mem (spongeOnly sp) := by rw [mu];exact ft
  refine chain (takeField z.pk c.k1 c.k2 13 5 z.n rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) pos u sp seed (0+z.n) (e.pass fu) (y.pass fu) up (u4.trans t4)
    (u13.trans ((kt 13 (by decide) (by decide)).trans h13)) u5 (u0.trans t0)
    (by rw [mu,pt]) (by omega)) ?_
  rintro v vp ⟨v0,kv,fv,pv,ev⟩
  have v4 := (kv 4 (by decide) (by decide)).trans (u4.trans t4)
  refine chain (c.rt v sp vp v4) ?_
  rintro q qp ⟨q4,q12,q15,q0,q13,mq⟩
  have fq : MemFrame s.mem q.mem (spongeOnly sp) := by
    rw [mq];exact fu.trans fv (fun _ _ h => ⟨h,h⟩)
  refine (takeField z.root c.t1 c.t2 12 13 z.n rfl rfl rfl rfl rfl (by decide) (by decide)
    (by decide) pos q sp root (0+z.n+z.n) (e.pass fq) (w.pass fq) qp (q4.trans v4)
    (q12.trans ((kv 12 (by decide) (by decide)).trans (u12.trans ((kt 12 (by decide) (by decide)).trans h12))))
    q13 (q0.trans v0) (by rw [mq,pv]) (by omega)).mono ?_
  rintro f ⟨f0,kf,ff,pf,ef⟩
  refine ⟨(kf 4 (by decide) (by decide)).trans (q4.trans v4),(kf 15 (by decide) (by decide)).trans
    (q15.trans ((kv 15 (by decide) (by decide)).trans (u15.trans (kt 15 (by decide) (by decide))))),
    f0,fq.trans ff (fun _ _ h => ⟨h,h⟩),pf,?_⟩
  rw [ef,bytes_frame fq _ _ (by simpa [spongeOnly,or_comm] using w.ok),mq,ev,
    bytes_frame fu _ _ (by simpa [spongeOnly,or_comm] using y.ok),mu,et,three,
    List.foldl_append,List.foldl_append]

end HMsg
end HarnessX86.Process
