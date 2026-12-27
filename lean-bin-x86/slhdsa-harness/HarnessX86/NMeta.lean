import HarnessX86.NEnter
import HarnessX86.NEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

theorem enterFacts (e : Env n z h s.mem) (f : fits i h) (bh : h < 2^32)
    (m : t.mem = init n z s h i) :
    MemFrame s.mem t.mem (inside n z h) ∧ slots s t.mem (z.sp+n.save) pushes ∧
    adrs t.mem (z.sp+n.header) = {z.address with word2 := h, word3 := i} := by
  have a := f.lt
  obtain ⟨tr,kp⟩ := e.bounds
  let q := spill s (z.sp+n.save) pushes
  let b := z.sp+n.header
  have g : MemFrame q t.mem [(b,b+28)] := by
    rw [m,init,addrMem]
    iterate 5 apply memFrame_write_in _ _ _ _ (by unfold b;simp;intros;omega)
    exact MemFrame.refl _ _
  have d : b+28 ≤ z.sp+n.save := by unfold b N.header N.save;omega
  refine ⟨(spill_frame s (z.sp+n.save) pushes).trans g ?_,slots.frame (spill_ok _ _ _) g ?_,?_⟩
  · have : z.sp ≤ b := by unfold b;omega
    simp [inside,N.frame,pushes];intros;omega
  · simp;omega
  rw [m,init,addrMem,adrs]
  simp only [Args.address,Spec.FORS_TREE,Spec.Adrs.mk.injEq]
  repeat' apply And.intro
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
                 | rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    all_goals first | omega | rfl | rw [Nat.sub_self] |
      rw [show z.sp+n.header+12-(z.sp+n.header+8)=4 by omega]

theorem retMem (m : Memory) (lo : 8 ≤ sp) (hr : ret < 2^47) :
    MemFrame m (m.writeLE (sp-8) 8 ret) [(sp-8,sp)] ∧
    (m.writeLE (sp-8) 8 ret).readLE (sp-8) 8 = ret :=
  ⟨(memFrame_writeLE' ..).mono (by simp;intros;omega),by rw [readLE_writeLE_self];omega⟩

def Done (n : N) (z : Args) (p : Spec.Params) (s : State) (i h : Nat) (t : State) :=
  t.regs 4 = BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (changed n z h) ∧
  outBytes t.mem z.dst n.n = value n z p s.mem i h

def Body (n : N) (p : Spec.Params) (h : Nat) : Prop :=
  ∀ (z : Args) (s : State) (i : Nat), Env n z h s.mem → fits i h → h < 2^32 →
    s.rip = BitVec.ofNat 64 (if h=0 then n.leaf else n.fork) → Branch z s i h →
    adrs s.mem (z.sp+n.header) = {z.address with word2 := h,word3 := i} →
    ReachesRet image (BitVec.ofNat 64 n.ep) s (Done n z p s i h)

theorem wrap (go : Enter n) (back : Return n) (body : Body n p h) : Correct n p h := by
  intro s z i ret e pc h4 r f hh ra hr
  have lo := e.lo
  have top := e.hi
  have dst := e.dst
  have fr : n.frame=n.save+56 := rfl
  refine bind (go s z i h pc h4 r top f.lt hh (e.wr (by omega) (by omega)) e.adLo e.adTop
    e.readable e.tree e.kind e.layer e.kp e.bounds.2) ?_
  rintro t tp rt ⟨q,mt⟩
  obtain ⟨ft,st,at0⟩ := enterFacts e f hh mt
  refine chain (body z t i (e.pass ft rt) f hh tp q at0) ?_
  rintro u up ⟨u4,fu,val⟩
  have ff := wide ft fu
  refine (back s u z.sp ret up u4 top hr
    ((ff.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    (st.frame fu (by simp [changed,core,pushes];omega))
    ((ff.readLE _ _ (by simp [writes];omega)).trans ra)).mono ?_
  rintro y ⟨y4,sy,my⟩
  rw [my,val,value,(e.same ft).1,(e.same ft).2]
  exact ⟨y4,sy,ff,rfl⟩

end Node
end HarnessX86.Process
