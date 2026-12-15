import HarnessX86.Words
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {m t : Memory} {base0 sp cap d p off n ptr next i a : Nat} {rs : List (Nat × Nat)} {ds : List Nat}

abbrev wordPtr (off : Nat) := Kind.word.fresh off
abbrev wordEnd (off cap : Nat) := Kind.word.endOff off cap
def wordCap (cap req : Nat) := max (max (cap+cap) req) 4

theorem wordCost (off cap : Nat) :
    base+off ≤ wordPtr off ∧ wordPtr off+4*cap = base+wordEnd off cap ∧
    off+4*cap ≤ wordEnd off cap ∧ wordEnd off cap ≤ off+4*cap+3 := by
  have b := Kind.places .word off
  have e := Kind.endpoint .word off cap
  change base+off ≤ wordPtr off ∧ wordPtr off ≤ base+off+3 at b
  change wordPtr off+4*cap = base+wordEnd off cap at e
  omega

theorem growWords (s : State) (q : Method) (sp d p cap len plus off ret : Nat) (ds : List Nat)
    (kind : q = .one32 ∨ q = .reserve32)
    (pc : s.rip = BitVec.ofNat 64 q.entry) (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (a : q.args s len plus)
    (pool : Pool s.mem off) (v : Words s.mem d p cap off ds)
    (lo : bssEnd+120 ≤ sp) (hi : sp ≤ d) (top : d+24 ≤ 2^47)
    (hw : s.mem.accessible (sp-120) 120 true) (hd : s.mem.accessible d 24 true)
    (hr : ret < 2^47) (ra : s.mem.readLE (sp-8) 8 = ret)
    (budget : wordEnd off (wordCap cap (len+plus)) ≤ limit) :
    let c := wordCap cap (len+plus)
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ Pool t.mem (wordEnd off c) ∧
      MemFrame s.mem t.mem (updated sp d (wordPtr off) (4*cap)) ∧
      Words t.mem d (wordPtr off) c (wordEnd off c) ds := by
  intro c
  have km : q.kind = .word := by rcases kind with rfl|rfl <;> rfl
  have frame : q.frame = 48 := by rcases kind with rfl|rfl <;> rfl
  have cp : q.alloc cap (len+plus) = c := by rcases kind with rfl|rfl <;> rfl
  have up : sp-48+q.frame = sp := by omega
  have hp : sp-48+q.frame-8 = sp-8 := by omega
  have e : Method.Space q (sp-48) d p cap (q.alloc cap (len+plus)) off s.mem := by
    refine ⟨pool,by omega,by omega,accessible_mono _ hw (by omega) (by omega),by omega,
      by omega,accessible_mono _ hd (by omega) (by omega),v.addr,?_,?_⟩
    · rw [km,cp];exact budget
    · rw [km];exact v.prior
  refine (q.run s _ _ _ _ len plus _ ret e pc (by rw [hp,h4]) h7 a v.count v.pointer
    hr (by rw [hp,ra])).mono ?_
  intro t r
  rw [cp] at r
  have f := r.frame
  unfold Method.footprint at f
  rw [km] at f
  have ft : MemFrame s.mem t.mem (updated sp d (wordPtr off) (4*cap)) := by
    change MemFrame _ _ [_,_,_,(wordPtr off,wordPtr off+4*cap)] at f
    exact f.mono (by simp [updated];intros;omega)
  have info := wordCost off c
  have eq : base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have bound : wordEnd off c ≤ limit := budget
  have small : cursor < 2^47 := by decide
  have old : cap ≤ c := by unfold c wordCap;omega
  have fit := v.fits
  have tp := r.pool
  have data := r.data
  have ptr := r.pointer
  rw [km] at tp data ptr
  refine ⟨r.stack.trans (by rw [up]),r.regs,tp,ft,r.count,ptr,
    (ft.readLE _ _ (by simp [updated];omega)).trans v.len,
    v.values.move (n:=4*cap) data (by omega),by omega,by omega,fun _ => by omega⟩

end Arena
end HarnessX86.Process
