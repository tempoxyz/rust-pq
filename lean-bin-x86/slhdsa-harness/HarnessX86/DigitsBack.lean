import HarnessX86.DigitsAcc
import HarnessX86.DigitsJoin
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

structure Back (z : D) : Prop where
  bound : z.pc+0x270 < 2^47
  pack : Pack z
  fill : Fill z
  select : Select z
  reload : Reload z
  merge : Merge z
  ret : Return z

theorem back16 : Back d16 :=
  ⟨by decide,pack16,fill16,select16,reload16,merge16,ret16⟩

theorem back24 : Back d24 :=
  ⟨by decide,pack24,fill24,select24,reload24,merge24,ret24⟩

theorem back32 : Back d32 :=
  ⟨by decide,pack32,fill32,select32,reload32,merge32,ret32⟩

def aux (sp origin : Nat) := [(sp-120,sp+56),(Arena.base+origin,cursor+8)]

theorem Back.prepare (b : Back z) (s : State) (sp origin ptr cap off : Nat) (ds : List Nat)
    (e : Space s.mem sp off) (w : Words s.mem (sp+32) ptr cap off ds)
    (l : Limit origin ptr cap off) (pos : 0 < ds.length)
    (pc : s.rip = BitVec.ofNat 64 z.pack) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r5 : s.regs 5 = BitVec.ofNat 64 (total ds)) (hc : total ds ≤ 960) :
    ReachesRet image (BitVec.ofNat 64 z.merge) s fun u =>
      ∃ p k last q, off ≤ last ∧ last ≤ origin+3072 ∧ ds.length+3 ≤ k ∧
        Buffers u.mem sp origin p k last q (total ds) ds ∧
        u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = BitVec.ofNat 64 q ∧
        u.regs 6 = BitVec.ofNat 64 ds.length ∧ MemFrame s.mem u.mem (aux sp origin) := by
  have lo := e.lo
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  obtain ⟨bd,first,mx,pl,cb⟩ := l
  have wf := w.fits
  have p0 := pl (by omega)
  have p1 := w.right e.pool (by omega)
  have cost := wordCost off 4
  refine chain (makeCheck b.pack b.fill b.bound s sp (total ds) off e pc r4 r5 hc (by omega)) ?_
  rintro t tp ⟨t4,t3,et,vt,ft⟩
  have wt := w.pass ft (by simp [extra] <;> omega) (by simp [extra];omega)
  have v : Buffers t.mem sp origin ptr cap (wordEnd off 4) (wordPtr off) (total ds) ds :=
    ⟨et,wt.later (by omega),vt,p0,by omega,by omega,by omega⟩
  refine (reserve b.select b.reload b.bound t sp origin ptr cap _ _ _ ds v tp t4 t3 pos cb
    (by omega) (by omega)).mono ?_
  rintro u ⟨p,k,last,onext,hi,fit,vu,u4,u3,u6,fu⟩
  exact ⟨p,k,last,wordPtr off,by omega,by omega,fit,vu,u4,u3,u6,
    ft.trans fu (by simp [extra,enlarged,aux];intros;omega)⟩

def resultWrites (sp origin d : Nat) := (d,d+24) :: aux sp origin

theorem Back.run (b : Back z) (s : State) (sp origin ptr cap off d : Nat) (ds : List Nat)
    (e : Space s.mem sp off) (w : Words s.mem (sp+32) ptr cap off ds)
    (l : Limit origin ptr cap off) (pos : 0 < ds.length)
    (pc : s.rip = BitVec.ofNat 64 z.pack) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r5 : s.regs 5 = BitVec.ofNat 64 (total ds)) (hc : total ds ≤ 960)
    (away : sp+128 ≤ d) (top : d+24 ≤ 2^47) (hd : s.mem.accessible d 24 true)
    (rd : s.mem.readLE (sp+64) 8 = d) :
    ReachesRet image (BitVec.ofNat 64 z.endAt) s fun u =>
      ∃ p k last, origin ≤ last ∧ last ≤ origin+3072 ∧ Arena.base+origin ≤ p ∧
        u.regs 4 = BitVec.ofNat 64 sp ∧ Space u.mem sp last ∧
        Words u.mem d p k last (ds++check (total ds)) ∧ MemFrame s.mem u.mem (resultWrites sp origin d) := by
  have lo := e.lo
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ Arena.base := by decide
  have pre := l.lo
  refine chain (b.prepare s sp origin ptr cap off ds e w l pos pc r4 r5 hc) ?_
  rintro t tp ⟨p,k,last,q,ol,hi,fit,v,t4,t3,t6,ft⟩
  have et := v.space
  have pool := et.pool
  have free := pool.free
  have p0 := v.pLo
  have p1 := v.digits.right pool (by omega)
  have q0 := v.qLo
  have q1 := v.qHi
  have sep := v.apart
  refine (b.merge t sp d p ds.length q tp t4 t3 t6 e.align away top (by omega) (by omega)
    (by omega) (et.wr (by omega) (by omega)) (by rw [ft.accessible];exact hd)
    (pool.rd (by omega) (by omega)) (pool.wr (by omega) (by omega))
    ((ft.readLE _ _ (by simp [aux];omega)).trans rd) v.digits.pointer).mono ?_
  rintro u ⟨u4,mu⟩
  obtain ⟨wu,fu⟩ := mergeHeader v fit away mu
  exact ⟨p,k,last,by omega,hi,p0,u4.trans t4,et.keep fu (by simp;omega) (by simp;omega),
    wu,ft.trans fu (by simp [resultWrites,aux];intros;omega)⟩

end Digits
end HarnessX86.Process
