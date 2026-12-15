import HarnessX86.WCPrepare
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

open Part

theorem startFacts (s : State) (sp pm cp off : Nat) (e : Area s.mem sp off)
    (pmh : pm < 2^47) (cph : cp < 2^47) (h : t.mem = startMem s sp pm cp) :
    MemFrame s.mem t.mem [(sp-8,sp+88)] ∧ slots s t.mem (sp+40) savedList ∧
    Area t.mem sp off ∧ t.mem.readLE (sp-8) 8 = 0x223ea3 ∧
    t.mem.readLE (sp+24) 8 = cp ∧ t.mem.readLE (sp+32) 8 = pm ∧
    Vec t.mem sp 1 0 off [] := by
  have lo := e.lo
  have got : 0x227da0+8 ≤ cursor := by decide
  have sep : cursor+8 ≤ bssEnd := by decide
  have f : MemFrame (spill s (sp+40) savedList) t.mem [(sp-8,sp+40)] := by
    rw [h];unfold startMem
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  have ft := (spill_frame s (sp+40) savedList).trans f (rs'' := [(sp-8,sp+88)])
    (by simp [savedList];intros;omega)
  refine ⟨ft,(spill_ok _ _ _).frame f (by simp),e.pass ft (e.pool.pass ft (by simp;omega) (by simp;omega)),
    ?_,?_,?_,?_,?_,?_,rfl,Nat.le_refl _,by decide,by omega⟩
  all_goals
    rw [h];unfold startMem
    repeat' first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    try rw [Nat.mod_eq_of_lt (by omega)]
    try rfl

def preBytes (n : Nat) : Bytes := [0,BitVec.ofNat 8 n]

theorem leadFacts (e : Area s.mem sp (off+8)) (v : Vec s.mem sp (Arena.base+off) 8 (off+8) [])
    (h : t.mem = leading s.mem sp (Arena.base+off) n) :
    MemFrame s.mem t.mem [(sp+16,sp+24),(Arena.base+off,Arena.base+(off+8))] ∧
    Area t.mem sp (off+8) ∧ Vec t.mem sp (Arena.base+off) 8 (off+8) (preBytes n) := by
  have lo := e.lo
  have lim := e.pool.free
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have sep : cursor+8 ≤ bssEnd := by decide
  have eq : Arena.base+limit = cursor := rfl
  have f : MemFrame s.mem t.mem [(sp+16,sp+24),(Arena.base+off,Arena.base+(off+8))] := by
    rw [h];unfold leading
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  refine ⟨f,e.pass f (e.pool.pass f (by simp;omega) (by simp;omega)),(f.readLE _ _ (by simp;omega)).trans v.head,
    (f.readLE _ _ (by simp;omega)).trans v.pointer,?_,?_,by simp [preBytes],v.addr,v.prior⟩
  · rw [h];unfold leading;rw [readLE_writeLE_self];rfl
  · rw [h];unfold leading
    change outBytes _ _ (1+1) = _
    rw [out_join,out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega),
      out_stable _ _ _ _ _ _ (by omega),out_store,out_stable _ _ _ _ _ _ (by omega),out_store]
    simp [leBytes,List.range_succ,preBytes]

end Context
end HarnessX86.Process
