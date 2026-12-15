/- The actual with_context routine, including both conditional reallocations,
zero-length branches, heap cursor accounting and the unaligned header move. -/
import HarnessX86.WCCompose
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

def writes (sp d off next : Nat) := (d,d+24) :: work sp off next

structure Output (s t : State) (sp d off : Nat) (msg ctx : Bytes) : Prop where
  stack : t.regs 4 = BitVec.ofNat 64 (sp+96)
  regs : saved s t
  result : ∃ ptr cap next, off+8 ≤ next ∧ next ≤ off+msg.length+2048 ∧
    Arena.base+off ≤ ptr ∧ 0 < cap ∧ Pool t.mem next ∧
    Vec t.mem d ptr cap next (Spec.withContext msg ctx) ∧
    MemFrame s.mem t.mem (writes sp d off next)

theorem correct (s : State) (sp d pm cp off ret : Nat) (msg ctx : Bytes)
    (pc : s.rip = 0x223e60#64) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+88))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (h6 : s.regs 6 = BitVec.ofNat 64 pm)
    (h2 : s.regs 2 = BitVec.ofNat 64 msg.length) (h1 : s.regs 1 = BitVec.ofNat 64 cp)
    (h8 : s.regs 8 = BitVec.ofNat 64 ctx.length)
    (lo : bssEnd+120 ≤ sp) (hd : sp+96 ≤ d) (hi : d+24 ≤ 2^47)
    (hw : s.mem.accessible (sp-120) 216 true) (wd : s.mem.accessible d 24 true)
    (rd : s.mem.accessible inputBase inputSize false)
    (ci : inputBase ≤ cp) (ch : cp+ctx.length ≤ bssEnd)
    (mi : inputBase ≤ pm) (mh : pm+msg.length ≤ bssEnd)
    (hc : outBytes s.mem cp ctx.length = ctx) (hm : outBytes s.mem pm msg.length = msg)
    (hn : ctx.length < 256) (pool : Pool s.mem off) (budget : off+msg.length+2048 ≤ limit)
    (hr : ret < 2^47) (ra : s.mem.readLE (sp+88) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t => Output s t sp d off msg ctx := by
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x227da0+8 ≤ cursor := by decide
  have end47 : bssEnd < 2^47 := by decide
  have e : Part.Area s.mem sp off :=
    ⟨pool,lo,by omega,accessible_mono _ hw (by omega) (by omega),rd⟩
  refine chain (setup s sp pm cp ctx.length off e pc h4 h6 h1 h8 hn (by omega)
    (by omega) (by omega) (accessible_mono _ hw (by omega) (by omega)) (by omega)) ?_
  intro t tp r
  refine chain (compose s t sp pm cp off msg ctx tp r h2 ci ch mi mh hc hm hn budget) ?_
  rintro u up ⟨p,c,next,onext,nb,p0,pos,u4,u3,u5,eu,vu,st,fu⟩
  refine (finish s u sp d (Spec.withContext msg ctx).length ret up u4 (u3.trans h7) u5 hd hi hr
    (by rw [encoded_len];omega) ((fu.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((fu.accessible _ _ _).trans wd) st ((fu.readLE _ _ (by simp [work];omega)).trans ra)).mono ?_
  rintro w ⟨w4,sw,mw⟩
  obtain ⟨fw,vw⟩ := deliver_ok eu vu pos (d:=d) (by omega)
  rw [← mw] at fw vw
  exact ⟨w4,sw,p,c,next,onext,nb,p0,pos,eu.pass fw (by simp;omega) (by simp;omega),vw,
    fu.trans fw (by simp [writes,work];intros;omega)⟩

end Context
end HarnessX86.Process
