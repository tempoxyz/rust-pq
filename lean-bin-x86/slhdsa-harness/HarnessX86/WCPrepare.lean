import HarnessX86.WCCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

namespace Part
variable {j : Part}

structure Code (j : Part) : Prop where
  test : Test j
  need : Need j
  resume : Resume j
  copy : Copy j
  commit : Commit j

theorem code (j : Part) : Code j := by
  cases j
  · exact ⟨testCtx,needCtx,resumeCtx,copyCtx,commitCtx⟩
  · exact ⟨testMsg,needMsg,resumeMsg,copyMsg,commitMsg⟩

theorem live (j : Part) : j.resized < 2^47 ∧ j.copied < 2^47 ∧ 24 ≤ j.slot ∧ j.slot ≤ 32 := by cases j <;> decide

structure Area (m : Memory) (sp off : Nat) : Prop where
  pool : Pool m off
  lo : bssEnd+120 ≤ sp
  hi : sp+40 ≤ 2^47
  stack : m.accessible (sp-120) 160 true
  input : m.accessible inputBase inputSize false

theorem Area.wr (e : Area m sp off) {a n : Nat} (lo : sp-120 ≤ a) (hi : a+n ≤ sp+40) :
    m.accessible a n true :=
  accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Area.pass {next : Nat} {rs : List (Nat × Nat)} (e : Area m sp off)
    (f : MemFrame m m1 rs) (p : Pool m1 next) : Area m1 sp next :=
  ⟨p,e.lo,e.hi,(f.accessible _ _ _).trans e.stack,(f.accessible _ _ _).trans e.input⟩

def region (sp p off : Nat) := [(sp-120,sp+24),(p,Arena.base+off),(cursor,cursor+8)]

def cost (cap len n : Nat) := max (max (cap+cap) (len+n)) 8

theorem prepare (j : Part) (s : State) (sp off ptr cap n : Nat) (xs : Bytes)
    (e : Area s.mem sp off) (v : Vec s.mem sp ptr cap off xs) (pos : 0 < cap)
    (pc : s.rip = BitVec.ofNat 64 j.head) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (h13 : s.regs 13 = BitVec.ofNat 64 ptr) (arg : s.regs j.arg = BitVec.ofNat 64 n)
    (a : j.entry s xs.length cap) (b : off+cost cap xs.length n ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 (if n=0 then j.copied else j.ready)) s fun t =>
      ∃ p c next, off ≤ next ∧ next ≤ off+cost cap xs.length n ∧
      ptr ≤ p ∧ xs.length+n ≤ c ∧ 0 < c ∧ c ≤ cost cap xs.length n ∧
      held s t ∧ j.fresh t p xs.length c ∧ Area t.mem sp next ∧ Vec t.mem sp p c next xs ∧
      MemFrame s.mem t.mem (region sp ptr next) := by
  have le := v.fits
  obtain ⟨b0,b1,b2⟩ := v.right e.pool pos
  have lo := e.lo
  have hi := e.hi
  have hw := e.wr (a:=sp) (n:=24) (by omega) (by omega)
  have got : 0x227da0+8 ≤ cursor := by decide
  have c : cursor+8 ≤ bssEnd := by decide
  have hc : cap ≤ limit := by have := e.pool.free;omega
  have hcost : cap ≤ cost cap xs.length n := by unfold cost;omega
  by_cases fits : xs.length+n ≤ cap
  · refine ((code j).test s ptr cap xs.length n pc h13 arg a fits hc).mono ?_
    rintro t ⟨kt,rt,mt⟩
    exact ⟨ptr,cap,off,by omega,by omega,(Nat.le_refl _),fits,pos,hcost,kt,rt,
      by rw [mt];exact e,by rw [mt];exact v,by rw [mt];exact MemFrame.refl _ _⟩
  have need : cap < xs.length+n := by omega
  have sz : xs.length+n ≤ limit := by unfold cost at b;omega
  have zr : n ≠ 0 := by omega
  rw [ite_eq_right zr]
  refine chain ((code j).need s sp cap xs.length n pc h4 arg a le need sz
    (by omega) (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,ta,st,mt⟩
  have ft : MemFrame s.mem t.mem [(sp-8,sp-8+8)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
  have et := e.pool.pass ft (by simp;omega) (by simp;omega)
  have vt := v.frame ft (by simp;omega) (by simp;omega)
  have rt : j.resized < 2^47 := by have := live j;omega
  refine chain (grow t .reserve8 sp sp ptr cap xs.length n off j.resized xs
    (.inr rfl) tp t4 t7 ta et vt lo (Nat.le_refl _) (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans hw) rt
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) b) ?_
  rintro u up ⟨u4,su,pp,fu,vu⟩
  let k := cost cap xs.length n
  have f := ft.trans fu (rs'' := region sp ptr (off+k)) (by
    have : cap ≤ k := hcost
    simp [region,updated];intros;omega)
  have eu := e.pass f pp
  have kp : 0 < k := by omega
  have kl : k ≤ limit := by have : off+k ≤ limit := b;omega
  have addr : Arena.base+off < 2^47 := by
    have := e.pool.free;unfold limit at this;unfold Arena.base;omega
  refine ((code j).resume u sp (Arena.base+off) k xs.length up u4 vu.head vu.pointer vu.len
    (by omega) (by omega) kl addr (eu.wr (by omega) (by omega))).mono ?_
  rintro w ⟨kw,rw0,mw⟩
  have hu := held.ofSaved (st.trans su) (u4.trans h4.symm)
  exact ⟨Arena.base+off,k,off+k,by omega,(Nat.le_refl _),by omega,by unfold k cost;omega,kp,(Nat.le_refl _),
    hu.trans kw,rw0,by rw [mw];exact eu,by rw [mw];exact vu,by rw [mw];exact f⟩

end Part

end Context
end HarnessX86.Process
