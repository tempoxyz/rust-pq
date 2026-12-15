import HarnessX86.ACheck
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

theorem consts : 0x227da0+8 ≤ Arena.base ∧ Arena.base+limit = cursor ∧
    cursor+8 ≤ bssEnd ∧ bssEnd < 2^47 := by decide

theorem keep.ofSaved (g : Layout q) (b : saved s t) : keep q s t := by
  intro r h
  rcases g.stable r h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact b.r3
  · exact b.r5
  · exact b.r12
  · exact b.r13
  · exact b.r14
  · exact b.r15

theorem keep.trans (k : keep q s t) (l : keep q t u) : keep q s u :=
  fun r h => (l r h).trans (k r h)

theorem reserve (g : Layout q) (test : Check q) (resumeQ : Resume q)
    (pc : s.rip = BitVec.ofNat 64 q.pc) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (args : inputs q s sp ptr xs.length) (lo : bssEnd+120 ≤ sp) (hi : sp+640 ≤ 2^47)
    (wr : s.mem.accessible (sp-120) 760 true)
    (v : Held s.mem (sp+q.d) origin credit ptr cap off xs)
    (budget : origin+credit+4*(xs.length+q.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 q.put) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ keep q s t ∧ MemFrame s.mem t.mem (area q sp origin) ∧
      ∃ ptr cap off, Pending t.mem (sp+q.d) origin credit ptr cap off xs q.n ∧ prior q t sp ptr xs.length := by
  obtain ⟨got,eq,edge,_⟩ := consts
  have d := g.d
  have size := g.width
  have baseLo := v.start
  refine chain (test s sp ptr xs.length cap pc h4 args (by omega) hi v.vec.fits v.size wr v.vec.head) ?_
  rintro t tp ⟨sv,post⟩
  by_cases h : cap < xs.length+q.n
  case neg =>
    rw [ite_eq_right h] at tp post
    obtain ⟨t4,k,mt⟩ := post
    refine ReachesRet.done tp ⟨t4,keep.ofSaved g sv,by rw [mt];exact MemFrame.refl _ _,
      ptr,cap,off,?_,k⟩
    rw [mt];exact v.fast (by omega) (by omega)
  rw [ite_eq_left h] at tp post
  obtain ⟨t4,t7,r,mt⟩ := post
  have ft : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have vt := v.pass ft (by simp <;> omega)
    (fun pos => by have := v.range pos;have := v.vec.fits;simp;omega)
    (v.pool.pass ft (by simp <;> omega) (by simp <;> omega))
  have tw := (ft.accessible _ _ _).trans wr
  have hr := g.ret
  refine chain (resize vt h size.1 budget tp t4 t7 r lo (by omega) (by omega)
    (accessible_mono _ tw (by omega) (by omega)) (accessible_mono _ tw (by omega) (by omega))
    hr (by rw [mt,readLE_writeLE_self];omega)) ?_
  rintro u up ⟨u4,su,fu,pu⟩
  have uw := (fu.accessible _ _ _).trans tw
  refine (resumeQ u sp _ _ up u4 hi (accessible_mono _ uw (by omega) (by omega))
    pu.vec.pointer pu.vec.len).mono ?_
  rintro w ⟨w4,pw,kw,mw⟩
  have f0 := ft.trans fu (rs'' := area q sp origin) (by simp [area,grown];intros;omega)
  refine ⟨w4,((keep.ofSaved g sv).trans (keep.ofSaved g su)).trans kw,?_,
    Arena.base+off,alloc cap xs.length q.n,off+alloc cap xs.length q.n,?_,pw⟩
  · rw [mw,cachePtr]
    split
    · exact memFrame_write_in f0 _ _ _ (by simp [area];intros;omega)
    · exact f0
  · rw [mw,cachePtr]
    split
    next h2 =>
      have fw := memFrame_writeLE' u.mem (sp+q.cache) 8 (Arena.base+off)
      have := g.skip h2
      have pr := pu.vec.prior (by have := pu.fits;omega)
      have whole := pu.vec.right pu.pool (by have := pu.fits;omega)
      have fit := pu.vec.fits
      exact pu.pass fw (by simp <;> omega) (by simp <;> omega)
        (pu.pool.pass fw (by simp <;> omega) (by simp <;> omega))
    · exact pu

end Append
end HarnessX86.Process
