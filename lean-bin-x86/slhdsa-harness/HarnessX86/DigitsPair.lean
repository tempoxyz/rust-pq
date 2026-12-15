import HarnessX86.DigitsInsert
import HarnessX86.Moves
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

/-- The two passes over a single input byte. The saved 32-bit accumulator
can be arbitrary on entry: only its low byte after the shift matters. -/
structure Active (s : State) (sp origin a ptr cap off j x : Nat) (ds : List Nat) : Prop where
  vec : VecState s.mem sp origin ptr cap off ds
  r4 : s.regs 4 = BitVec.ofNat 64 sp
  r0 : s.regs 0 = BitVec.ofNat 64 ptr
  r5 : s.regs 5 = BitVec.ofNat 64 j
  r13 : s.regs 13 = BitVec.ofNat 64 ds.length
  r14 : s.regs 14 = BitVec.ofNat 64 a
  r12 : s.regs 12 = BitVec.ofNat 64 x
  r15 : s.regs 15 = 0
  size : x < 2^32

theorem Front.pair (c : Front z) (s : State) (sp origin a ptr cap off j x : Nat) (ds : List Nat)
    (v : Active s sp origin a ptr cap off j x ds) (pc : s.rip = BitVec.ofNat 64 z.read)
    (h : j < z.n) (l : ds.length = 2*j)
    (ha : a+z.n ≤ 2^47) (hr : s.mem.accessible a z.n false) :
    let b := (s.mem.bytes (a+j)).toNat
    ReachesRet image (BitVec.ofNat 64 (if j+1=z.n then z.sums else z.read)) s fun t =>
      ∃ p k last y, off ≤ last ∧ Active t sp origin a p k last (j+1) y (ds++[b/16,b%16]) ∧
        MemFrame s.mem t.mem (region sp origin last) := by
  intro b
  let y := carry x (s.mem.bytes (a+j))
  have hy : y < 2^32 := carry_lt _ _
  have yh : y / 16 % 16 = b/16 := hi4 _ _
  have yl : y % 16 = b%16 := lo4 _ _
  refine chain (c.high s a j x pc v.r5 v.r12 v.r15 h v.size ha v.r14 hr) ?_
  rintro t tp ⟨t5,t12,t15,t3,kt⟩
  obtain ⟨t4,t0,t14,t13,mt⟩ := kt
  have vt : VecState t.mem sp origin ptr cap off ds := mt.symm ▸ v.vec
  have hi := c.insert t sp origin ptr cap off (y/16) ds vt tp (t4.trans v.r4) (t0.trans v.r0)
    (t13.trans v.r13) t3 (by omega) (by omega)
  rw [ite_eq_right (by omega : ds.length+1 ≠ 2*z.n),yh] at hi
  refine chain hi ?_
  rintro u up ⟨p,k,next,onext,vu,ku,u0,u13,fu⟩
  obtain ⟨u4,u5,u12,u14,u15⟩ := ku
  refine chain (c.low u y up (u12.trans t12) (u15.trans t15) hy) ?_
  rintro w wp ⟨w5,w12,w15,w3,kw⟩
  obtain ⟨w4,w0,w14,w13,mw⟩ := kw
  let part := ds++[b/16]
  have size : part.length = ds.length+1 := by simp [part]
  have vw : VecState w.mem sp origin p k next part := by rw [mw];exact vu
  have low := c.insert w sp origin p k next y part vw wp (w4.trans (u4.trans (t4.trans v.r4)))
    (w0.trans u0) (by rw [size,w13,u13]) w3 hy (by omega)
  rw [show (if part.length+1 = 2*z.n then z.sums else z.read) =
    (if j+1=z.n then z.sums else z.read) by split <;> split <;> first | rfl | omega,yl] at low
  refine low.mono ?_
  rintro q ⟨p',k',last,nlast,vq,kq,q0,q13,fq⟩
  obtain ⟨q4,q5,q12,q14,q15⟩ := kq
  have eq : part++[b%16] = ds++[b/16,b%16] := by simp [part]
  rw [← eq]
  rw [mt] at fu;rw [mw] at fq
  exact ⟨p',k',last,y,by omega,⟨vq,q4.trans (w4.trans (u4.trans (t4.trans v.r4))),q0,
    q5.trans (w5.trans (u5.trans t5)),by rw [List.length_append];exact q13,
    q14.trans (w14.trans (u14.trans (t14.trans v.r14))),q12.trans (w12.trans (u12.trans t12)),
    q15.trans w15,hy⟩,combine fu fq (Nat.le_refl _) nlast⟩

end Digits
end HarnessX86.Process
