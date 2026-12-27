import HarnessX86.DigitsEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}

variable {origin endOff : Nat} {rs : List (Nat × Nat)}

structure Space (m : Memory) (sp off : Nat) : Prop where
  lo : bssEnd+120 ≤ sp
  hi : sp+128 ≤ 2^47
  align : sp%16 = 0
  stack : m.accessible (sp-120) 248 true
  pool : Pool m off

theorem Space.wr (e : Space m sp off) (lo : sp-120 ≤ a) (hi : a+n ≤ sp+128) :
    m.accessible a n true := accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Space.pass (e : Space m sp off) (f : MemFrame m m1 rs) (p : Pool m1 endOff) :
    Space m1 sp endOff := ⟨e.lo,e.hi,e.align,(f.accessible _ _ _).trans e.stack,p⟩

theorem Space.keep (e : Space m sp off) (f : MemFrame m m1 rs)
    (g : Outside 0x227da0 8 rs) (c : Outside cursor 8 rs) :
    Space m1 sp off := e.pass f (e.pool.pass f g c)

/-- A geometric growth bound charges prior allocations and alignment slack
to the current capacity. It suffices even for the 64-digit instance. -/
structure Limit (origin ptr cap off : Nat) : Prop where
  budget : origin+3072 ≤ limit
  lo : origin ≤ off
  hi : off ≤ origin+12*cap
  baseOk : 0 < cap → Arena.base+origin ≤ ptr
  capped : cap ≤ 128

theorem Limit.more (h : Limit origin ptr cap off) (i : Nat) (hi : i < 64) (eq : i = cap) :
    let c := wordCap cap 0
    let next := wordEnd off c
    next ≤ limit ∧ Limit origin (wordPtr off) c next ∧ i < c := by
  intro c next
  have := wordCost off c
  obtain ⟨bd,lo,bb,_,_⟩ := h
  have size : c = max (cap+cap) 4 := by simp [c,wordCap]
  refine ⟨?_,⟨bd,?_,?_,?_,?_⟩,?_⟩ <;> (try unfold next) <;> omega

def region (sp origin last : Nat) :=
  [(sp-120,sp),(sp+8,sp+32),(Arena.base+origin,Arena.base+last),(cursor,cursor+8)]

theorem combine {m2 : Memory} {first mid last : Nat} (a : MemFrame m m1 (region sp origin mid))
    (b : MemFrame m1 m2 (region sp first last)) (lo : origin ≤ first) (hi : mid ≤ last) :
    MemFrame m m2 (region sp origin last) :=
  a.trans b (by simp [region];intros;omega)

structure VecState (m : Memory) (sp origin ptr cap off : Nat) (ds : List Nat) : Prop where
  space : Space m sp off
  words : Words m (sp+8) ptr cap off ds
  budget : Limit origin ptr cap off

theorem VecState.push (v : VecState m sp origin ptr cap off ds)
    (fit : ds.length < cap) (hx : i < 2^32) :
    let u := pushWord m (sp+8) ptr ds.length i
    VecState u sp origin ptr cap off (ds++[i]) ∧ MemFrame m u (region sp origin off) := by
  intro u
  have lo := v.space.lo
  have p := v.budget.baseOk (by omega)
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have b := v.words.right v.space.pool (by omega)
  have f : MemFrame m u [(sp+8+16,sp+8+16+8),(ptr+4*ds.length,ptr+4*ds.length+4)] := by
    unfold u pushWord
    exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  exact ⟨⟨v.space.keep f (by simp;omega) (by simp;omega),
    v.words.push v.space.pool (by omega) fit hx,v.budget⟩,f.mono (by simp [region];intros;omega)⟩

end Digits
end HarnessX86.Process
