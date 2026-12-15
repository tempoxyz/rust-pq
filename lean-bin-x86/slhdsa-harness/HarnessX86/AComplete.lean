import HarnessX86.APrepare
import HarnessX86.APut
import HarnessX86.AGrow24
import HarnessX86.AGrow32
import HarnessX86.ASave24
import HarnessX86.ASave32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Append
open Arena
variable {m m1 m2 : Memory} {sp d origin credit ptr cap off n a len ret : Nat}
  {s t u : State} {rs : List (Nat × Nat)} {xs ys : Bytes}
variable {q : Site}

structure Code (q : Site) : Prop where
  layout : Layout q
  test : Check q
  resumeQ : Resume q
  store : Put q

theorem codeSecret16 : Code secret16 :=
  ⟨layoutSecret16,checkSecret16,resumeSecret16,putSecret16⟩
theorem codeSibling16 : Code sibling16 :=
  ⟨layoutSibling16,checkSibling16,resumeSibling16,putSibling16⟩
theorem codeChain16 : Code chain16 :=
  ⟨layoutChain16,checkChain16,resumeChain16,putChain16⟩
theorem codeXmss16 : Code xmss16 :=
  ⟨layoutXmss16,checkXmss16,resumeXmss16,putXmss16⟩
theorem codeSecret24 : Code secret24 :=
  ⟨layoutSecret24,checkSecret24,resumeSecret24,putSecret24⟩
theorem codeSibling24 : Code sibling24 :=
  ⟨layoutSibling24,checkSibling24,resumeSibling24,putSibling24⟩
theorem codeChain24 : Code chain24 :=
  ⟨layoutChain24,checkChain24,resumeChain24,putChain24⟩
theorem codeXmss24 : Code xmss24 :=
  ⟨layoutXmss24,checkXmss24,resumeXmss24,putXmss24⟩
theorem codeSecret32 : Code secret32 :=
  ⟨layoutSecret32,checkSecret32,resumeSecret32,putSecret32⟩
theorem codeSibling32 : Code sibling32 :=
  ⟨layoutSibling32,checkSibling32,resumeSibling32,putSibling32⟩
theorem codeChain32 : Code chain32 :=
  ⟨layoutChain32,checkChain32,resumeChain32,putChain32⟩
theorem codeXmss32 : Code xmss32 :=
  ⟨layoutXmss32,checkXmss32,resumeXmss32,putXmss32⟩

/-- The exact capacity check, possible grow/copy, register reload, SIMD
store and length commit, with a single budget bound for both branches. -/
theorem Code.runCached (c : Code q) (pc : s.rip = BitVec.ofNat 64 q.pc)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (args : inputs q s sp ptr xs.length)
    (lo : bssEnd+120 ≤ sp) (hi : sp+640 ≤ 2^47) (al : sp%16=0)
    (wr : s.mem.accessible (sp-120) 760 true)
    (v : Held s.mem (sp+q.d) origin credit ptr cap off xs)
    (budget : origin+credit+4*(xs.length+q.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      MemFrame s.mem t.mem (area q sp origin) ∧
      ∃ pt ct last, Held t.mem (sp+q.d) origin credit pt ct last (xs ++ outBytes s.mem (sp+q.src) q.n) ∧
        live q s t sp pt (xs.length+q.n) ∧
        (q.mode=2 → t.mem.readLE (sp+q.cache) 8=pt) := by
  have g := c.layout
  obtain ⟨_,_,edge,_⟩ := consts
  have sz := g.width
  refine chain (reserve g c.test c.resumeQ pc h4 args lo hi wr v budget) ?_
  rintro t tp ⟨t4,k,ft,⟨p,b,o,h,r⟩⟩
  have l := g.separate
  have cache := g.distinct
  have fit := h.fits
  obtain ⟨lb,_,ub⟩ := h.vec.right h.pool (by omega)
  have tw := (ft.accessible _ _ _).trans wr
  refine (c.store t sp p xs.length tp t4 r al (by omega) hi (by omega)
    (accessible_mono _ tw (by omega) (by omega)) (h.pool.wr (by omega) (by omega)) h.vec.pointer).mono ?_
  rintro u ⟨⟨u4,hp,hl,ku,loads⟩,mu⟩
  obtain ⟨ready,fu⟩ := commit h (by omega) (by omega) mu
  rw [bytes_frame ft _ _ (by simp [area];omega)] at ready
  refine ⟨ft.trans fu (by simp [changes,area];intros;omega),p,b,o,ready,
    ⟨u4,hp,hl,k.trans ku,?_⟩,?_⟩
  · intro r i ri
    have := g.reads r i ri
    rw [loads r i ri,ft.readLE _ _ (by simp [area];omega)]
  · intro eq
    have := g.skip eq
    exact (fu.readLE _ _ (by simp [changes];omega)).trans (r.2.2 eq)

theorem Code.run (c : Code q) (pc : s.rip = BitVec.ofNat 64 q.pc)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) (args : inputs q s sp ptr xs.length)
    (lo : bssEnd+120 ≤ sp) (hi : sp+640 ≤ 2^47) (al : sp%16=0)
    (wr : s.mem.accessible (sp-120) 760 true)
    (v : Held s.mem (sp+q.d) origin credit ptr cap off xs)
    (budget : origin+credit+4*(xs.length+q.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      MemFrame s.mem t.mem (area q sp origin) ∧
      ∃ pt ct last, Held t.mem (sp+q.d) origin credit pt ct last (xs ++ outBytes s.mem (sp+q.src) q.n) ∧
        live q s t sp pt (xs.length+q.n) := by
  exact (c.runCached pc h4 args lo hi al wr v budget).mono fun _ ⟨f,p,b,o,h,regs,_⟩ =>
    ⟨f,p,b,o,h,regs⟩

end Append
end HarnessX86.Process
