import HarnessX86.VArea
import HarnessX86.Memcmp
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

def answer (s : State) (b : Bool) := (s.regs 0).setWidth 8 = (if b then 1#8 else 0#8)

def root (v : V) (m : Memory) (sp : Nat) :=
  let bytes := outBytes m (sp+v.root) v.n
  if v.n=16 then bytes else bytes.reverse

def eqRoot (v : V) (m : Memory) (sp : Nat) :=
  outBytes m (sp+v.node) v.n == root v m sp

def Test (v : V) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 v.test → s.regs 4 = BitVec.ofNat 64 sp →
    sp+v.frame ≤ 2^47 → s.mem.accessible sp v.frame true →
    ReachesRet image (BitVec.ofNat 64 v.ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = s.mem ∧ answer t (eqRoot v s.mem sp)

def agree (m : Memory) (sp n : Nat) := ∀ i < n, m.bytes (sp+32+i) = m.bytes (sp+(31-i))

def FromByte (pc ep n i : Nat) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 pc → s.regs 4 = BitVec.ofNat 64 sp →
    sp+64 ≤ 2^47 → s.mem.accessible sp 64 true → agree s.mem sp i →
    ReachesRet image (BitVec.ofNat 64 ep) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ t.mem = s.mem ∧
      ∀ b : Bool, (b=true ↔ agree s.mem sp n) → answer t b

theorem eqWide (m : Memory) (v : V) (sp : Nat) (h : v.node = 32) (a : v.root+v.n=32) (w : v.n ≠ 16) :
    eqRoot v m sp = true ↔ agree m sp v.n := by
  rw [eqRoot,beq_iff_eq,root,h,ite_eq_right w]
  constructor
  · intro e i b
    have y : i < (outBytes m (sp+32) v.n).length := by simpa only [out_len] using b
    have q : (outBytes m (sp+32) v.n)[i] = (outBytes m (sp+v.root) v.n).reverse[i]'(by simpa [out_len] using b) := by simp only [e]
    rw [List.getElem_reverse] at q
    simp only [outBytes,List.getElem_map,List.getElem_range,List.length_map,List.length_range] at q
    rw [q,show sp+v.root+(v.n-1-i)=sp+(31-i) by omega]
  · intro e
    apply List.ext_getElem (by simp [out_len])
    intro i b c
    rw [List.getElem_reverse]
    simp only [out_len] at b ⊢
    simp only [outBytes,List.getElem_map,List.getElem_range]
    rw [e i b,show sp+(31-i) = sp+v.root+(v.n-1-i) by omega]


theorem setAL (x : BitVec 64) (b : BitVec 8) :
    (x &&& 18446744073709551360#64 ||| b.setWidth 64).setWidth 8 = b := by
  rw [BitVec.setWidth_or,BitVec.setWidth_and]
  simp

theorem agreeNext (h : agree m sp i) (b : m.bytes (sp+32+i) - m.bytes (sp+(31-i)) = 0#8) :
    agree m sp (i+1) := by
  intro j hj
  rcases Nat.lt_or_ge j i with hj'|hj'
  · exact h j hj'
  · rw [show j=i by omega];exact (sub8_eq_zero ..).mp b

theorem noMatch (i : Nat) (h : i < n) (b : Bool) (hb : b=true ↔ agree m sp n)
    (ne : ¬ m.bytes (sp+32+i) - m.bytes (sp+(31-i)) = 0#8) : b=false := by
  cases b with
  | false => rfl
  | true => exact (ne ((sub8_eq_zero ..).mpr (hb.mp rfl i h))).elim

macro "v_cmp " i:num " to " nx:num ep:num : tactic => `(tactic| (
  intro k s sp pc h4 top wr ag
  janus64_run [ofNat_readLE_one,byte_chain] until [$nx,$ep]
  · rename_i hb
    exact k _ sp rfl h4 top wr (agreeNext ag hb)
  · rename_i hb
    intro b h
    rw [noMatch $i (by decide) b h hb]
    rfl))


theorem oneLeft (h : agree m sp i) (b : Bool) (hb : b=true ↔ agree m sp (i+1)) :
    (if m.bytes (sp+32+i)-m.bytes (sp+(31-i)) = 0#8 then 1#8 else 0#8) =
      (if b then 1#8 else 0#8) := by
  by_cases e : m.bytes (sp+32+i)-m.bytes (sp+(31-i)) = 0#8
  · rw [ite_eq_left e,hb.mpr (agreeNext h e)];rfl
  · rw [ite_eq_right e,noMatch i (by omega) b hb e];rfl

macro "v_last" : tactic => `(tactic| (
  intro s sp pc h4 top wr ag
  janus64_run [ofNat_readLE_one,byte_chain]
  intro b h
  simp only [answer,setRegF,ite_true,setAL]
  exact oneLeft ag b h))

theorem testWide (v : V) (n : v.node=32) (a : v.root+v.n=32) (w : v.n≠16)
    (room : 64 ≤ v.frame) (start : FromByte v.test v.ep v.n 0) : Test v := by
  intro s sp pc h4 top wr
  refine (start s sp pc h4 (by omega) (accessible_mono _ wr (by omega) (by omega))
    (by intro i hi;omega)).mono ?_
  rintro t ⟨t4,mt,h⟩
  exact ⟨t4,mt,h _ (eqWide s.mem v sp n a w)⟩

end Verify
end HarnessX86.Process
