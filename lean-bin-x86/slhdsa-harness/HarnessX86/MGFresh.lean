import HarnessX86.MGReserve
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Scratch
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

def freshArea (sp d off : Nat) := [(sp-120,sp),(d,d+24),(Arena.base+off,cursor+8)]

theorem fresh (e : Space sp h s.mem) (p : Pool s.mem off)
    (g : request t sp d 0 n) (pc : t.rip=0x208a00#64)
    (mt : t.mem=(vacant s.mem d).writeLE (sp-8) 8 ret)
    (hr : ret<2^47) (lb : sp≤d) (ub : d+24≤sp+h)
    (sz : 8≤n) (room : off+n≤limit) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧ MemFrame s.mem u.mem (freshArea sp d off) ∧
      Pool u.mem (off+n) ∧ Vec u.mem d (Arena.base+off) n (off+n) [] := by
  have lo := e.low
  have bot : 0x227db0≤bssEnd := by decide
  have ce := Buffer.floor.2.1
  have edge := Buffer.floor.2.2.2
  obtain ⟨f,v⟩ := init s.mem d off
  have k : MemFrame (vacant s.mem d) t.mem [(sp-8,sp)] := by
    rw [mt];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have g0 := f.trans k (rs'':=[(sp-8,sp),(d,d+24)]) (by simp;intros;omega)
  have vt := v.frame k (by simp;omega) (by simp;omega)
  have nc : Method.reserve8.alloc 0 (0+n)=n := by simp [Method.alloc,Method.minCap];omega
  have c := Arena.grow t .reserve8 sp d 1 0 0 n off ret [] (Or.inr rfl) pc g.1 g.2.1 g.2.2
    (p.pass g0 (by simp;omega) (by simp;omega)) vt (by omega) lb (by have := e.high;omega)
    ((g0.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((g0.accessible _ _ _).trans (e.wr (by omega) (by omega))) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) (by rw [nc];exact room)
  dsimp only at c
  rw [nc] at c
  refine c.mono ?_
  rintro u ⟨u4,gu,pu,fu,vu⟩
  exact ⟨u4,gu,g0.trans fu (by simp [updated,freshArea];intros;omega),pu,vu⟩

def memCall (s : State) (sp d a n : Nat) :=
  s.regs 4=BitVec.ofNat 64 (sp-8) ∧ s.regs 7=BitVec.ofNat 64 d ∧
  s.regs 6=BitVec.ofNat 64 a ∧ s.regs 2=BitVec.ofNat 64 n

theorem copyToHeap (e : Space sp h s.mem) (p : Pool s.mem off)
    (g : memCall t sp d a n) (pc : t.rip=0x205990#64) (mt : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (hr : ret<2^47) (lb : Arena.base≤d) (ub : d+n≤Arena.base+off)
    (top : a+n≤2^47) (apart : a+n≤d ∨ sp≤a) (rd : s.mem.accessible a n false) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧ MemFrame s.mem u.mem [(sp-8,sp),(d,d+n)] ∧
      Pool u.mem off ∧ outBytes u.mem d n=outBytes s.mem a n := by
  have lo := e.low
  have hi := e.high
  have free := p.free
  obtain ⟨bot,ce,ct,le⟩ := Buffer.floor
  refine (move s t sp d a n ret pc g.1 g.2.1 g.2.2.1 g.2.2.2 mt (by omega) (by omega) hr
    (by omega) top (by omega) (by omega) (by omega) (p.wr lb (by omega)) rd
    (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,_,gu,fu,b⟩
  exact ⟨u4,gu,fu,p.pass fu (by simp;omega) (by simp;omega),b⟩


end Sha.Scratch
end HarnessX86.Process
