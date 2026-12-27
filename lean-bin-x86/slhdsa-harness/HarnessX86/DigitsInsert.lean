import HarnessX86.DigitsReady
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

theorem Remain.prev (h : Remain t u) (r : saved s t) (w : t.regs 4 = s.regs 4) : Remain s u :=
  ⟨h.1.trans w,h.2.1.trans r.r5,h.2.2.1.trans r.r12,h.2.2.2.1.trans r.r14,h.2.2.2.2.trans r.r15⟩

theorem Front.insert (c : Front z) (s : State) (sp origin ptr cap off x : Nat) (ds : List Nat)
    (v : VecState s.mem sp origin ptr cap off ds) (pc : s.rip = BitVec.ofNat 64 z.test)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (h0 : s.regs 0 = BitVec.ofNat 64 ptr)
    (h13 : s.regs 13 = BitVec.ofNat 64 ds.length) (h3 : s.regs 3 = BitVec.ofNat 64 x)
    (hx : x < 2^32) (hl : ds.length < 2*z.n) :
    ReachesRet image (BitVec.ofNat 64 (if ds.length+1 = 2*z.n then z.sums else z.read)) s fun u =>
      ∃ p k last, off ≤ last ∧ VecState u.mem sp origin p k last (ds++[x%16]) ∧
        Remain s u ∧ u.regs 0 = BitVec.ofNat 64 p ∧ u.regs 13 = BitVec.ofNat 64 (ds.length+1) ∧
        MemFrame s.mem u.mem (region sp origin last) := by
  have small := c.size.2
  refine chain (c.room s sp origin ptr cap off ds v pc h4 h0 h13 (by omega)) ?_
  rintro t tp ⟨p,k,last,more,fit,vt,st,t4,t0,ft⟩
  have e := vt.space
  have wp := vt.words.right e.pool (by omega)
  have lo := e.lo
  have bot : cursor ≤ bssEnd := by decide
  refine (c.save t sp p ds.length x tp t4 t0 (st.r13.trans h13) (st.r3.trans h3) hx hl
    (by omega) e.hi (e.wr (by omega) (by omega)) (e.pool.wr (by omega) (by omega))).mono ?_
  rintro u ⟨ku,u0,u13,mu⟩
  obtain ⟨vu,fu⟩ := vt.push fit (i:=x%16) (by omega)
  rw [← mu] at vu fu
  exact ⟨p,k,last,more,vu,ku.prev st (t4.trans h4.symm),u0.trans t0,u13,
    ft.trans fu (fun _ _ h => ⟨h,h⟩)⟩

end Digits
end HarnessX86.Process
