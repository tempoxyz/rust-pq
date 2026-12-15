import HarnessX86.DigitsPair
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

structure Source (m : Memory) (sp origin a n : Nat) (msg : Bytes) : Prop where
  top : a+n ≤ 2^47
  outside : a+n ≤ Arena.base+origin ∨ cursor+8 ≤ a ∧ a+n ≤ sp-120 ∨ sp+128 ≤ a
  read : m.accessible a n false
  value : outBytes m a n = msg
  length : msg.length = n

theorem Source.pass {msg : Bytes} (h : Source m sp origin a n msg)
    {rs : List (Nat × Nat)} (f : MemFrame m m1 rs) (o : Outside a n rs) :
    Source m1 sp origin a n msg :=
  ⟨h.top,h.outside,(f.accessible _ _ _).trans h.read,(bytes_frame f _ _ o).trans h.value,h.length⟩

theorem Source.keep (h : Source m sp origin a n xs) (e : Space m1 sp last)
    (f : MemFrame m m1 (region sp origin last)) (le : origin ≤ last) :
    Source m1 sp origin a n xs := by
  have lo := e.lo
  have b := e.pool.free
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have a := h.outside
  exact h.pass f (by simp [region];omega)

theorem Front.loop (c : Front z) (sp origin a : Nat) (msg : Bytes) (k : Nat) :
    ∀ (s : State) (ptr cap off j x : Nat), j+k = z.n →
    Active s sp origin a ptr cap off j x (digs (msg.take j)) → Source s.mem sp origin a z.n msg →
    s.rip = BitVec.ofNat 64 (if j=z.n then z.sums else z.read) →
    ReachesRet image (BitVec.ofNat 64 z.sums) s fun t =>
      ∃ p q last, off ≤ last ∧ VecState t.mem sp origin p q last (digs msg) ∧
        t.regs 4 = BitVec.ofNat 64 sp ∧ MemFrame s.mem t.mem (region sp origin last) := by
  induction k with
  | zero =>
    intro s ptr cap off j x hi v h pc
    have endN : j = z.n := by omega
    rw [ite_eq_left endN] at pc
    have finish := v.vec
    rw [List.take_of_length_le (by rw [h.length,endN];omega)] at finish
    exact ReachesRet.done pc ⟨ptr,cap,off,Nat.le_refl _,finish,v.r4,MemFrame.refl _ _⟩
  | succ k ih =>
    intro s ptr cap off j x hi v h pc
    have len := h.length
    have lt : j < msg.length := by omega
    rw [ite_eq_right (by omega : j ≠ z.n)] at pc
    refine chain (c.pair s sp origin a ptr cap off j x _ v pc (by omega)
      (by rw [digs_length,List.length_take,Nat.min_eq_left (by omega)]) h.top h.read) ?_
    rintro t tp ⟨p,q,next,y,le,w,ft⟩
    have eq : s.mem.bytes (a+j) = msg[j] := by
      have g := out_get s.mem a z.n j (by omega)
      simp only [h.value] at g
      exact g.symm
    rw [eq,← digs_take_succ msg j lt] at w
    refine (ih t p q next (j+1) y (by omega) w
      (h.keep w.vec.space ft w.vec.budget.lo) tp).mono ?_
    rintro u ⟨p',q',last,le',f,u4,fu⟩
    exact ⟨p',q',last,by omega,f,u4,combine ft fu (Nat.le_refl _) le'⟩

def startArea (sp : Nat) := [(sp+8,sp+32),(sp+64,sp+120)]

theorem startOK (s t : State) (sp d origin : Nat) (e : Space s.mem sp origin)
    (hd : d < 2^47) (budget : origin+3072 ≤ limit) (mt : t.mem = startMem s sp d) :
    MemFrame s.mem t.mem (startArea sp) ∧ slots s t.mem (sp+72) pushes ∧
    t.mem.readLE (sp+64) 8 = d ∧ VecState t.mem sp origin 4 0 origin [] := by
  have lo := e.lo
  have got : 0x227da0+8 ≤ cursor := by decide
  have bot : cursor+8 ≤ bssEnd := by decide
  have f : MemFrame (spill s (sp+72) pushes) t.mem [(sp+8,sp+32),(sp+64,sp+72)] := by
    rw [mt];unfold startMem
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp <;> intros <;> omega)
  have ft := (spill_frame s (sp+72) pushes).trans f (rs'' := startArea sp)
    (by simp [startArea,pushes];intros;omega)
  have et := e.keep ft (by simp [startArea];omega) (by simp [startArea];omega)
  refine ⟨ft,(spill_ok _ _ _).frame f (by simp [pushes]),?_,et,⟨?_,?_,?_,by simp [Values],
    by simp,by decide,by omega⟩,⟨budget,Nat.le_refl _,by omega,by omega,by decide⟩⟩
  all_goals
    rw [mt];unfold startMem
    simp only [Nat.add_assoc,Nat.reduceAdd]
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rfl

end Digits
end HarnessX86.Process
