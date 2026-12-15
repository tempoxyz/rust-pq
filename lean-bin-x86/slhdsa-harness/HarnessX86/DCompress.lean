import HarnessX86.DBack
import HarnessX86.DScheduleProof
import HarnessX86.DRSites1
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

/-- The SHA-2 routines read K, IV and shuffle masks from the linked
read-only segment and branch indirectly through these two GOT entries. -/
structure Constants (m : Memory) : Prop where
  rom : Rom m
  copy : HasCopy m
  fill : HasSet m

theorem Constants.pass (c : Constants m) (f : MemFrame m m1 rs)
    (o : Outside 0x200000 0x27db0 rs) : Constants m1 :=
  ⟨c.rom.frame f (o.of_sub (by decide) (by decide)),c.copy.frame f (o.of_sub (by decide) (by decide)),
    (f.accessible _ _ _).trans c.fill.1,(f.readLE _ _ (o.of_sub (by decide) (by decide))).trans c.fill.2⟩

theorem constantsAt {b : Boot} {op set : BitVec 8} (h : AtSet b op set xs s) : Constants s.mem :=
  ⟨ofSet h,h.tables.copy,h.zeroFill⟩
namespace W64
open Spec.SHA512 (Word schedule compress)
variable {v : List Word} {z : Vector} {p : Nat}

/-- One complete linked SHA-512 compression. Input state, data and output
may alias one another; none can overlap this callee's private frame. -/
theorem correct (s : State) (sp d p a i n ret : Nat) (pc : s.rip=0x211600#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (sp+1384)) (h7 : s.regs 7=BitVec.ofNat 64 d)
    (h6 : s.regs 6=BitVec.ofNat 64 p) (h2 : s.regs 2=BitVec.ofNat 64 a)
    (h1 : s.regs 1=BitVec.ofNat 64 n) (h8 : s.regs 8=BitVec.ofNat 64 i)
    (hi : i+128≤n) (ha : a+n≤2^47) (lo : 0x227db0≤sp-8) (hs : sp+1392≤2^47)
    (hd : d+64≤2^47) (hp : p+64≤2^47)
    (na : sp+1392≤a+i ∨ a+i+128≤sp-8) (nd : sp+1392≤d ∨ d+64≤sp-8)
    (np : sp+1392≤p ∨ p+64≤sp-8)
    (hw : s.mem.accessible (sp-8) 1400 true) (rs : s.mem.accessible (a+i) 128 false)
    (wd : s.mem.accessible d 64 true) (rp : s.mem.accessible p 64 false)
    (c : Constants s.mem) (hr : ret<2^47) (ra : s.mem.readLE (sp+1384) 8=ret)
    (b : Bank s.mem p v) (hv : v.length=8) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun z =>
      z.regs 4=BitVec.ofNat 64 (sp+1392) ∧ saved s z ∧
      MemFrame s.mem z.mem [(sp-8,sp+1384),(d,d+64)] ∧
      Bank z.mem d (compress v (outBytes s.mem (a+i) 128)) := by
  refine chain (schedule64 s sp a i n pc h4 h2 h1 h8 hi ha lo (by omega) (by omega)
    (accessible_mono _ hw (by omega) (by omega)) rs c.copy c.fill) ?_
  rintro t tp ⟨t4,t14,t3,sl,f,sch⟩
  refine chain (init t sp p tp t4 (t14.trans h6) (by omega) hp
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((f.accessible _ _ _).trans rp) (b.pass f (by simp [hv];omega)) hv) ?_
  rintro u up ⟨u4,u1,u3,regs,u12,mu⟩
  have g : MemFrame t.mem u.mem [(sp,sp+56)] := by rw [mu];exact scratch_ok _ _ _
  have fg := f.trans g (rs'':=[(sp-8,sp+1384)]) (by simp;intros;omega)
  refine chain (round2118c0.correct (sp:=sp) (p:=sp+696) (by rfl) (by omega) up u4 u1 regs
    ((fg.accessible _ _ _).trans (accessible_read_of_write _ (accessible_mono _ hw (by omega) (by omega))))
    (c.rom.frame fg (by simp;omega)) (sch.pass g (by simp))) ?_
  rintro t' pp ⟨r4,_,k,mr,al,rv⟩
  have q : cache t' sp v := cache_ok ((k 12 (by decide)).trans u12) (mr.trans mu)
  have fr : MemFrame s.mem t'.mem [(sp-8,sp+1384)] := by rw [mr];exact fg
  refine chain (back t' sp d pp r4 ((k 3 (by decide)).trans (u3.trans (t3.trans h7)))
    (by omega) hd ((fr.accessible _ _ _).trans (accessible_read_of_write _
      (accessible_mono _ hw (by omega) (by omega)))) ((fr.accessible _ _ _).trans wd) q al rv) ?_
  rintro w wp ⟨w4,mw⟩
  rw [← feed_spec] at mw
  have fw : MemFrame t'.mem w.mem [(d,d+64)] := by rw [mw]; exact writeState_frame _ _ _
  have fs := fr.trans fw (rs'':=[(sp-8,sp+1384),(d,d+64)]) (by simp)
  have sw : slots s w.mem (sp+1336) pushes := by
    refine slots.frame ?_ fw (by simp [pushes];omega)
    rw [mr]
    exact sl.frame g (by simp)
  refine (leave s w sp ret wp w4 hs hr ((fs.accessible _ _ _).trans
    (accessible_mono _ hw (by omega) (by omega))) sw ((fs.readLE _ _ (by simp;omega)).trans ra)).mono ?_
  rintro z ⟨z4,zs,mz⟩
  exact ⟨z4,zs,by rw [mz];exact fs,by rw [mz,mw];exact state_ok _ _ _ (compress_size _ _)⟩

end W64

end Sha
end HarnessX86.Process
