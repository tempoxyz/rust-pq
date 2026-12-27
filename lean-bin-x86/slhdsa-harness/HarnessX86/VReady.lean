import HarnessX86.VArea
import HarnessX86.VLaunch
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

abbrev V.args (v : V) (sp : Nat) (p : Spec.Params) (i x T L : Nat) : Recovery.Args :=
  ⟨sp-32-v.r.frame,sp+v.tmp,seed,v.ht p+x,p.hp,L,i,T⟩

def pushed (sp : Nat) := [(sp-40,sp)]

theorem stackArgs (v : V) (m : Memory) (lo : 40 ≤ sp) (hi : i < 2^32) (tree : T < 2^64)
    (small : v.back < 2^47) :
    let m1 := argsMem v sp i T m
    MemFrame m m1 (pushed sp) ∧ m1.readLE (sp-40) 8 = v.back ∧
    m1.readLE (sp-32) 8 = seed ∧ m1.readLE (sp-24) 8 = T ∧ m1.readLE (sp-16) 4 = i := by
  simp only [argsMem]
  refine ⟨?_,?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [pushed] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
                 | rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    all_goals (try simp only [Nat.sub_self,Nat.pow_zero,Nat.div_one]) <;> first | rfl | decide | omega

theorem xmssInputs (g : Layout v) (pr : Profile v p) (e : Area v sp m)
    (pool : Pool m off) (budget : off+3072 ≤ limit) (hi : i < p.d) (ht : T < 2^64) (hl : L < 2^32)
    (le : x+p.xmssSigBytes ≤ v.total p) :
    Recovery.Inputs v.r (v.args sp p i x T L) m off (sp+v.node) := by
  have lo := e.lo
  have top := e.hi
  have al := e.al
  have sz := g.room.1
  have align := g.aligned.1
  have width := g.width
  have bounds := g.buf
  have fr : v.frame=v.save+56 := rfl
  have hp := pr.valid.hp_pos
  have hn := pr.valid.hp_le
  have d := pr.valid.d_le
  obtain ⟨first,last,_,bl,bh⟩ := pr.fits g
  have size := pr.len g
  obtain ⟨_,_,a,b,c⟩ := bot
  refine ⟨⟨?_,?_,?_,?_,?_,e.wr ?_ ?_,e.rd ?_ ?_,?_,ht,hl,e.const⟩,pool,budget,⟨hp,hn⟩,
    ?_,?_,e.wr ?_ ?_,?_,?_,?_,e.rd ?_ ?_,?_,?_,accessible_read_of_write _ (e.wr ?_ ?_)⟩ <;>
    (try simp only [Recovery.Away]) <;> omega

def sub (v : V) (sp off : Nat) :=
  Recovery.callWrites v.r (sp-32-v.r.frame) (sp+v.tmp) off

theorem shaped (g : Layout v) (lo : bssEnd+2048 ≤ sp)
    (a : MemFrame m m1 (pushed sp)) (b : MemFrame m1 m2 (sub v sp off)) :
    MemFrame m m2 (paths v sp) := by
  have := g.room.1
  exact a.trans b (by simp [pushed,sub,Recovery.callWrites,Recovery.inner,paths,g.width];intros;omega)

theorem pushFree (lo : bssEnd+2048 ≤ sp) (f : MemFrame m m1 (pushed sp)) (pool : Pool m off) :
    Pool m1 off := by
  obtain ⟨_,_,a,b,_⟩ := bot
  exact pool.pass f (by simp [pushed];omega) (by simp [pushed];omega)

end Verify
end HarnessX86.Process
