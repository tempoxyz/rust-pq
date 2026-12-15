import HarnessX86.Hashes
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Hash

/-- A readable slice may be in an earlier arena allocation or a caller's frame. -/
structure Slice (m : Memory) (sp a n : Nat) : Prop where
  hi : a+n ≤ 2^47
  sep : a+n ≤ sp-808 ∨ sp ≤ a
  rd : m.accessible a n false

variable {c : Hash} {s : State} {m t : Memory} {sp d a seed n x y ret : Nat}
  {rs : List (Nat × Nat)}

theorem Slice.pass (r : Slice m sp a n) (f : MemFrame m t rs) : Slice t sp a n :=
  ⟨r.hi,r.sep,(f.accessible _ _ _).trans r.rd⟩

theorem Code.call (h : c.Code) (w : c.n = n) (s : State) (sp d seed a x y ret : Nat)
    (pc : s.rip = BitVec.ofNat 64 c.entry) (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 seed)
    (h2 : s.regs 2 = BitVec.ofNat 64 a) (h1 : s.regs 1 = BitVec.ofNat 64 x)
    (h8 : c.two = true → s.regs 8 = BitVec.ofNat 64 y)
    (ra : s.mem.readLE (sp-8) 8 = ret) (hr : ret < 2^47)
    (lo : 0x230000+808 ≤ sp) (al : sp%16 = 0) (top : d+n ≤ 2^47)
    (above : sp ≤ d) (stack : s.mem.accessible (sp-808) 808 true)
    (out : s.mem.accessible d n true) (g : Tables s.mem)
    (p : Slice s.mem sp seed n) (q : Slice s.mem sp a 28)
    (i : Slice s.mem sp x n) (j : Slice s.mem sp y n) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ MemFrame s.mem t.mem [(sp-808,sp-8),(d,d+n)] ∧
      outBytes t.mem d n = Spec.shake256 (c.message s.mem seed a x y) n := by
  obtain ⟨_,_,_,align,_,small,_⟩ := h.good
  have sub : sp-c.frame+c.frame=sp := by omega
  have a1 := p.sep
  have a2 := q.sep
  have a3 := i.sep
  have a4 := j.sep
  have arg : c.Args s (sp-c.frame) d seed a x y := by
    refine ⟨pc,by rw [sub,h4],h7,h6,h2,h1,h8,by omega,by omega,by omega,by rw [w];exact top,
      accessible_mono _ stack (by omega) (by omega),by rw [w];exact out,g,
      ?_,q.hi,?_,?_,?_,?_,?_,?_,?_,q.rd,?_,?_⟩
    all_goals try rw [w]
    all_goals first | exact p.hi | exact i.hi | exact j.hi | exact p.rd | exact i.rd | exact j.rd | omega
  refine (h.correct arg ret (by rw [sub,ra]) hr).mono ?_
  rintro t ⟨t4,st,ft,out⟩
  rw [sub] at t4 ft
  rw [w] at ft out
  exact ⟨t4,st,ft.mono (by simp;intros;omega),out⟩

end Hash
end HarnessX86.Process
