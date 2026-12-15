import HarnessX86.ArenaRelocate
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

def writes (k : Kind) (sp d old off : Nat) :=
  [(sp-8,sp+40),(d,d+24),(cursor,cursor+8),(k.fresh off,k.fresh off+k.bytes old)]

def Done (k : Kind) (s : State) (sp d ptr old cap off : Nat) (t : State) : Prop :=
  t.regs 4 = BitVec.ofNat 64 (sp+48) ∧ saved s t ∧
  Pool t.mem (k.endOff off cap) ∧ MemFrame s.mem t.mem (writes k sp d old off) ∧
  t.mem.readLE d 8 = 0 ∧ t.mem.readLE (d+8) 8 = k.fresh off ∧ t.mem.readLE (d+16) 8 = k.bytes cap ∧
  outBytes t.mem (k.fresh off) (k.bytes old) = outBytes s.mem ptr (k.bytes old)

theorem resultInfo (m : Memory) (d p size : Nat) (hp : p < 2^47) (hs : size ≤ limit) :
    let r := result m d p size
    MemFrame m r [(d,d+24)] ∧ r.readLE d 8 = 0 ∧ r.readLE (d+8) 8 = p ∧ r.readLE (d+16) 8 = size := by
  unfold limit at hs
  simp only [result]
  refine ⟨?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  all_goals omega

theorem Code.run (c : Code k) (e : Space k sp d ptr old cap off s.mem)
    (pc : s.rip = BitVec.ofNat 64 k.entry) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+40))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 old)
    (h2 : s.regs 2 = BitVec.ofNat 64 ptr) (h1 : s.regs 1 = BitVec.ofNat 64 cap) (h : k.Layout s)
    (ra : s.mem.readLE (sp+40) 8 = ret) (hr : ret < 2^47) :
    ReachesRet image (BitVec.ofNat 64 ret) s (Done k s sp d ptr old cap off) := by
  obtain ⟨lft,rgt,cut,top,nonzero,live⟩ := fixed e
  have low : 0x227da0+8 ≤ base := by decide
  have hi := e.hi
  have below := e.below
  have diff := (k.places off).1
  have e0 : s.mem.accessible sp 40 true := accessible_mono _ e.stack (by omega) (by omega)
  refine chain (c.entry s sp cap pc h4 h1 h hi e.bounds.1 e0) ?_
  rintro t pt ⟨t4,t7,t6,ts,tn,tk,metaT,mt⟩
  have ft : MemFrame s.mem t.mem [(sp,sp+40)] := by
    rw [mt]
    simpa only [k.depth,Nat.reduceMul] using spill_frame s sp k.pushed
  have keep : slots s t.mem sp k.pushed := by rw [mt]; exact spill_ok s sp k.pushed
  have et := e.pass ft (by simp;omega) (by simp;omega)
  refine chain (c.relocate et pt t4 tn (t6.trans h6) (ts.trans h2) metaT) ?_
  rintro u pu ⟨u4,u7,un,uk,u3,pool,fu,copy⟩
  have part := ft.trans fu (rs'' := writes k sp d old off) (by simp [moving,writes];intros;omega)
  refine chain (c.emit u d _ _ pu (u7.trans (t7.trans h7)) u3 (un.trans tn) e.top live e.bounds.2.1
    (by rw [part.accessible];exact e.writable)) ?_
  rintro v pv ⟨v4,vk,mv⟩
  have ri := resultInfo u.mem d _ _ live e.bounds.2.1
  rw [← mv] at ri
  obtain ⟨fr,z,ptrEq,sizeEq⟩ := ri
  have all := part.trans fr (rs'' := writes k sp d old off) (by simp [writes];intros;omega)
  have slot := keep.frame fu (by rw [k.depth];simp [moving];omega)
  have slot' := slot.frame fr (by rw [k.depth];simp;omega)
  refine (c.restore s v sp ret pv (v4.trans (u4.trans t4)) hi hr
    (by rw [all.accessible];exact accessible_mono _ e.stack (by omega) (by omega))
    slot' (by rw [all.readLE _ _ (by simp [writes];omega),ra]) (vk.trans (uk.trans tk))).mono ?_
  rintro w ⟨w4,sw,mw⟩
  refine ⟨w4,sw,?_⟩
  rw [mw]
  refine ⟨pool.pass fr (by simp;omega) (by simp;omega),all,z,ptrEq,sizeEq,?_⟩
  rw [bytes_frame fr _ _ (by simp;omega),copy]
  by_cases ho : old = 0
  · rw [ho,k.zero];rfl
  obtain ⟨_,prev⟩ := e.prior (by omega)
  exact bytes_frame ft _ _ (by simp;omega)

end Arena
end HarnessX86.Process
