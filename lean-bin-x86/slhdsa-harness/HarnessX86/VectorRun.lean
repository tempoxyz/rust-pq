import HarnessX86.VectorSpace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

namespace Method
variable {q : Method} {len plus : Nat}

/-- The linked allocation helper, its copy (if any), and the vector's
capacity and pointer writes. The length slot at d+16 is untouched. -/
theorem run (q : Method) (s : State) (sp d ptr old len plus off ret : Nat)
    (e : Space q sp d ptr old (q.alloc old (len+plus)) off s.mem)
    (pc : s.rip = BitVec.ofNat 64 q.entry)
    (h4 : s.regs 4 = BitVec.ofNat 64 (sp+q.frame-8)) (h7 : s.regs 7 = BitVec.ofNat 64 d)
    (a : q.args s len plus) (h0 : s.mem.readLE d 8 = old) (h1 : s.mem.readLE (d+8) 8 = ptr)
    (hr : ret < 2^47) (ra : s.mem.readLE (sp+q.frame-8) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s (q.Post s sp d ptr old (q.alloc old (len+plus)) off) := by
  obtain ⟨m,l,b,ar,_⟩ := setup q
  let cap := q.alloc old (len+plus)
  have ca : cap ≤ limit := by
    have a : q.kind.endOff off cap ≤ limit := e.fits
    have c := q.kind.endpoint off cap
    have w := (q.kind.nonneg cap).1
    have p := (q.kind.places off).1
    omega
  have capEq : cap = max (max (old+old) (len+plus)) q.minCap := rfl
  have high := e.hi
  have low := e.lo
  have sep := e.below
  have c := impl q
  refine chain (c.enter s sp d old ptr len plus pc h4 h7 a h0 h1 (by omega) (by omega) e.hp sep
    e.top (by omega) (accessible_mono _ e.stack (by omega) (by omega)) e.writable) ?_
  rintro t pt ⟨t4,t7,t6,t2,t1,lt,t3,t14,t12,t13,t15,t5,bp,mt⟩
  obtain ⟨es,ks,addr,ft⟩ := e.before (len:=len) (plus:=plus) rfl mt
  have wt : t.regs 4 = BitVec.ofNat 64 (sp-48+40) := by rw [t4,show sp-8=sp-48+40 by omega]
  have avail : t.mem.readLE (sp-48+40) 8 = q.after := by rw [show sp-48+40=sp-8 by omega,addr]
  refine chain (c.grow.run es pt wt t7 t6 t2 t1 lt avail ar) ?_
  rintro u pu ⟨u4,su,pool,fu,z,pu8,_,copy⟩
  rw [Nat.sub_add_cancel (by omega : 48 ≤ sp)] at u4
  have zero : u.mem.readLE (sp+q.buffer) 4 = 0 := by
    rw [readLE_eight] at z; omega
  have w := ft.trans fu (rs'' := q.footprint sp d old off) (by simp [footprint,writes];intros;omega)
  have upper := (fixed es).2.2.2.2.2
  have loc := (fixed es).2.2.1
  have endp := (fixed es).2.1
  have base0 : 0x227da0+8 ≤ cursor := by decide
  have stackU : u.mem.accessible sp q.frame true :=
    (w.accessible _ _ _).trans (accessible_mono _ e.stack (by omega) (by omega))
  refine chain (c.install u sp d _ cap pu u4 (su.r3.trans (t3.trans h7)) (su.r14.trans t14)
    (fun h => su.r5.trans (bp h)) zero pu8 sep e.top ca upper stackU
    ((w.accessible _ _ _).trans e.writable)) ?_
  rintro v pv ⟨v4,kv,mv⟩
  have ri := installed u.mem d (q.kind.fresh off) cap upper ca
  rw [← mv] at ri
  obtain ⟨fr,g0,g1⟩ := ri
  have all := w.trans fr (rs'' := q.footprint sp d old off) (by simp [footprint];intros;omega)
  have slots' := (ks.frame fu (by simp [writes];omega)).frame fr (by simp;omega)
  have sv : kept q s t := ⟨t12,t13,t15,t5⟩
  refine (c.close s v _ _ pv (v4.trans u4) high hr ((fr.accessible _ _ _).trans stackU)
    slots' (by rw [all.readLE _ _ (by simp [footprint];omega),ra])
    ((sv.afterCall su).trans kv)).mono ?_
  rintro x ⟨x4,sx,mx⟩
  refine ⟨x4,sx,?_,?_,?_,?_,?_⟩ <;> rw [mx]
  · exact pool.pass fr (by simp;omega) (by simp;omega)
  · exact all
  · exact g0
  · exact g1
  · rw [bytes_frame fr _ _ (by simp;omega),copy]
    by_cases ho : old = 0
    · rw [ho,q.kind.zero];rfl
    have prev := (e.prior (by omega)).2
    have diff := (q.kind.places off).1
    exact bytes_frame ft _ _ (by simp;omega)

end Method

end Arena
end HarnessX86.Process
