/- Linked wots_digits entry through RET: both nibble pushes, the paired
checksum loop, the three checksum digits and both final reserve branches. -/
import HarnessX86.DigitsBack
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

structure Code (z : D) : Prop where
  front : Front z
  middle : Checksum z
  back : Back z

theorem code16 : Code d16 := ⟨front16,sumCode16,back16⟩

theorem code24 : Code d24 := ⟨front24,sumCode24,back24⟩

theorem code32 : Code d32 := ⟨front32,sumCode32,back32⟩

def writes (sp d origin : Nat) :=
  [(sp-120,sp+120),(d,d+24),(Arena.base+origin,cursor+8)]

structure Result (s t : State) (sp d origin : Nat) (ds : List Nat) : Prop where
  regs : saved s t
  stack : t.regs 4 = BitVec.ofNat 64 (sp+128)
  vector : ∃ ptr cap last, origin ≤ last ∧ last ≤ origin+3072 ∧ Arena.base+origin ≤ ptr ∧
    Pool t.mem last ∧ Words t.mem d ptr cap last ds
  frame : MemFrame s.mem t.mem (writes sp d origin)

theorem Code.run (c : Code z) (s : State) (sp d a origin ret : Nat) (msg : Bytes)
    (e : Space s.mem sp origin) (h : Source s.mem sp origin a z.n msg)
    (pc : s.rip = BitVec.ofNat 64 z.pc) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+120))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (away : sp+128 ≤ d) (top : d+24 ≤ 2^47) (hd : s.mem.accessible d 24 true)
    (budget : origin+3072 ≤ limit) (hr : ret < 2^47) (ra : s.mem.readLE (sp+120) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t => Result s t sp d origin (digits msg) := by
  have lo := e.lo
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ cursor := by decide
  obtain ⟨np,sm⟩ := c.front.size
  have len : (digs msg).length = 2*z.n := by rw [digs_length,h.length]
  have bd : total (digs msg) ≤ 960 := by unfold total;omega
  refine chain (c.front.split s sp d a origin msg e h pc h4 h7 h6 (by omega) budget) ?_
  rintro t tp ⟨p,k,off,v,t4,dt,st,ft⟩
  refine chain (c.middle.run t sp origin p k off (digs msg) len (digs_le _) v tp t4) ?_
  rintro u up ⟨u4,u5,wu,fu⟩
  have eu := v.space.keep fu (by simp;omega) (by simp;omega)
  refine chain (c.back.run u sp origin p k off d (digs msg) eu wu v.budget (by omega) up u4 u5 bd
    away top (by rw [fu.accessible,ft.accessible];exact hd)
    ((fu.readLE _ _ (by simp)).trans dt)) ?_
  rintro j jp ⟨p',k',last,lb,ub,pl,j4,ej,wj,fj⟩
  have f := fu.trans fj (rs'' := resultWrites sp origin d)
    (by simp [resultWrites,aux];intros;omega)
  have allF := ft.trans f (rs'' := writes sp d origin)
    (by simp [writes,frontWrites,resultWrites,aux];intros;omega)
  refine (c.back.ret s j sp ret jp j4 e.hi hr (ej.wr (by omega) (by omega))
    (st.frame f (by simp [pushes,resultWrites,aux];omega))
    ((allF.readLE _ _ (by simp [writes];omega)).trans ra)).mono ?_
  rintro w ⟨w4,sw,mw⟩
  exact ⟨sw,w4,⟨p',k',last,lb,ub,pl,by rw [mw];exact ej.pool,by rw [mw];exact wj⟩,by rw [mw];exact allF⟩

theorem Code.correct (c : Code z) (p : Spec.Params) (width : p.n = z.n) (lg : p.lgw = 4)
    (l1 : p.len1 = 2*p.n) (l2 : p.len2 = 3)
    (s : State) (sp d a origin ret : Nat) (msg : Bytes)
    (e : Space s.mem sp origin) (h : Source s.mem sp origin a z.n msg)
    (pc : s.rip = BitVec.ofNat 64 z.pc) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+120))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 a)
    (away : sp+128 ≤ d) (top : d+24 ≤ 2^47) (hd : s.mem.accessible d 24 true)
    (budget : origin+3072 ≤ limit) (hr : ret < 2^47) (ra : s.mem.readLE (sp+120) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t => Result s t sp d origin (Spec.wotsDigits p msg) := by
  rw [spec p lg l1 l2 (by rw [width];exact c.front.size.2) msg (h.length.trans width.symm)]
  exact c.run s sp d a origin ret msg e h pc h4 h7 h6 away top hd budget hr ra

end Digits
end HarnessX86.Process
