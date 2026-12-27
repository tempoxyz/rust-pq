import HarnessX86.WCPut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

namespace Part
variable {j : Part}

theorem append (j : Part) (s : State) (sp off ptr cap a : Nat) (xs ys : Bytes)
    (e : Area s.mem sp off) (v : Vec s.mem sp ptr cap off xs) (pos : 0 < cap)
    (pc : s.rip = BitVec.ofNat 64 j.head) (h4 : s.regs 4 = BitVec.ofNat 64 sp)
    (h13 : s.regs 13 = BitVec.ofNat 64 ptr) (arg : s.regs j.arg = BitVec.ofNat 64 ys.length)
    (a0 : j.entry s xs.length cap) (bd : off+cost cap xs.length ys.length ≤ limit)
    (adr : s.mem.readLE (sp+j.slot) 8 = a) (src : outBytes s.mem a ys.length = ys)
    (ai : inputBase ≤ a) (ah : a+ys.length ≤ bssEnd) :
    ReachesRet image (BitVec.ofNat 64 j.finish) s fun t =>
      ∃ p c next, off ≤ next ∧ next ≤ off+cost cap xs.length ys.length ∧
      ptr ≤ p ∧ 0 < c ∧ c ≤ cost cap xs.length ys.length ∧
      held s t ∧ j.Next t p (xs++ys).length c ∧ Area t.mem sp next ∧
      Vec t.mem sp p c next (xs++ys) ∧ MemFrame s.mem t.mem (region sp ptr next) := by
  refine chain (prepare j s sp off ptr cap ys.length xs e v pos pc h4 h13 arg a0 bd) ?_
  rintro t tp ⟨p,c,last,lo,hi,pt,fit,cp,cb,kt,rt,et,vt,ft⟩
  obtain ⟨pp,pcap,pcursor⟩ := vt.right et.pool cp
  have po := et.pool.free
  have l : cursor+8 = inputBase := rfl
  have baseEq : Arena.base+limit = cursor := rfl
  have low := e.lo
  have high := e.hi
  have slot := live j
  refine chain (put j t sp last p c a xs ys et vt cp tp (kt.1.trans h4)
    ((kt.argEq j).trans arg) rt fit
    (by rw [ft.readLE _ _ (by simp [region];omega),adr])
    (by rw [bytes_frame ft _ _ (by simp [region];omega),src]) ai ah) ?_
  rintro u up ⟨ku,ru,eu,count,addr,data,fu⟩
  have h := kt.trans ku
  have wf := ft.trans fu (rs'' := region sp ptr last) (by simp [region];intros;omega)
  have capB := (et.capBound vt cp).2
  refine ((code j).commit u sp p xs.length c ys.length up (h.1.trans h4)
    ((h.argEq j).trans arg) ru fit capB (by omega) (eu.wr (by omega) (by omega))).mono ?_
  rintro w ⟨kw,rw0,mw⟩
  have fw : MemFrame u.mem w.mem [(sp+16,sp+16+8)] := by rw [mw];exact memFrame_writeLE' _ _ _ _
  have got : 0x227da0+8 ≤ Arena.base := by decide
  refine ⟨p,c,last,lo,hi,pt,cp,cb,h.trans kw,by rw [List.length_append];exact rw0,
    eu.pass fw (eu.pool.pass fw (by simp;omega) (by simp;omega)),?_,
    wf.trans fw (by simp [region];intros;omega)⟩
  refine ⟨(fw.readLE _ _ (by simp)).trans count,(fw.readLE _ _ (by simp)).trans addr,
    ?_,?_,by rw [List.length_append];exact fit,vt.addr,vt.prior⟩
  · have bound : limit < 2^64 := by decide
    rw [mw,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega),List.length_append]
  · rw [List.length_append,bytes_frame fw _ _ (by simp;omega),data]

end Part

end Context
end HarnessX86.Process
