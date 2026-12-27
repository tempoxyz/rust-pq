import HarnessX86.MHRand
import HarnessX86.MHEntry
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def pairArea (sp d off : Nat) :=
  [(sp-120,sp),(d,d+24),(Arena.base+off,cursor+8)]

theorem pair_pass (e : Env q z m) (l : Layout q) (o : z.origin≤off)
    (f : MemFrame m m1 (pairArea z.sp (q.hdr z.sp inner) off)) : Env q z m1 := by
  have := l.frame;have := l.dig
  exact e.pass l (f.mono (by simp [changes,pairArea,Config.hdr];intros;split <;> omega))

theorem pair_hd (l : Layout q) (z : Args) (inner : Bool) :
    z.sp≤q.hdr z.sp inner ∧ q.hdr z.sp inner+24≤z.sp+q.frame := by
  have := l.frame;have := l.dig
  unfold Config.hdr;split <;> omega

theorem beginPair (h : Real q) (e : Env q z m) (p : Pool m off)
    (o : z.origin≤off) (room : off+3*q.n≤limit)
    (pc : s.rip=0x208a00#64) (r : armed q z inner s)
    (g : Scratch.request s z.sp (q.hdr z.sp inner) 0 q.n)
    (ms : s.mem=(Scratch.vacant m (q.hdr z.sp inner)).writeLE (z.sp-8) 8 (q.reqPC inner)) :
    ReachesRet image (BitVec.ofNat 64 (q.twoPC inner)) s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ across q z inner u ∧
      MemFrame m u.mem (pairArea z.sp (q.hdr z.sp inner) off) ∧ Pool u.mem (off+3*q.n) ∧
      Vec u.mem (q.hdr z.sp inner) (Arena.base+(off+q.n)) (2*q.n) (off+3*q.n) z.r := by
  have l := h.layout
  have lo := e.space.low
  have hi := e.top
  have mn := l.min
  have ap := e.rand.apart
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  obtain ⟨lb,ub⟩ := pair_hd l z inner
  have rt : q.reqPC inner<2^47 ∧ q.twoPC inner<2^47 := by
    rcases h with rfl|rfl|rfl <;> cases inner <;> decide
  let prior := {s with mem:=m}
  refine chain (Scratch.fresh (s:=prior) e.space p g pc ms rt.1 lb (by omega) (by omega) (by omega)) ?_
  rintro t tp ⟨t4,gt,ft,pt,vt⟩
  have f : MemFrame m t.mem (pairArea z.sp (q.hdr z.sp inner) off) := ft
  have et := pair_pass e l o f
  refine chain (ask h inner t z _ tp t4 (r.pass gt) vt.head vt.pointer vt.len (by omega)
    (by omega) (et.wr (by omega) (by omega)) et.rand.hi et.rand.read (by omega)
    (pt.wr (by omega) (by omega)) (by omega)) ?_
  rintro u up ⟨ug,ur,mu⟩
  obtain ⟨fr,pr,vr⟩ := insert_ok h et pt vt (used:=0) rfl et.rand (by omega) lb ub
  let a := {t with mem:=insert q t.mem (q.hdr z.sp inner) (Arena.base+off) 0 z.a}
  have ea : Scratch.Space z.sp (q.frame+8) a.mem := et.space.pass fr (by simp;omega)
  have nc : Method.reserve8.alloc q.n (q.n+q.n)=2*q.n := by simp [Method.alloc,Method.minCap];omega
  rw [show off+3*q.n=off+q.n+2*q.n by omega]
  refine (Scratch.reserve (s:=a) ea pr vr ur up mu rt.2 lb (by omega) nc (by omega)).mono ?_
  rintro w ⟨w4,gw,fw,pw,vw⟩
  exact ⟨w4,ug.pass gw,f.trans (fr.trans fw (rs'':=pairArea z.sp (q.hdr z.sp inner) off)
    (by simp [pairArea,Scratch.touched];intros;omega)) (fun _ _ q => ⟨q,q⟩),pw,vw⟩


end Sha.Message
end HarnessX86.Process
