import HarnessX86.NMeta
import HarnessX86.NLeaf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

def prf (z : Args) (i : Nat) :=
  {z.address.setTypeAndClear Spec.FORS_PRF with keypair := z.kp, word3 := i}

def localWrites (n : N) (sp : Nat) :=
  [(sp-808,sp),(sp+n.off,sp+n.off+28),(sp+n.tmp,sp+n.tmp+n.n)]

theorem secretFacts (g : Layout n) (e : Env n z 0 m) (f : fits i 0)
    (mem : m1 = secret n z i m) :
    MemFrame m m1 (localWrites n z.sp) ∧
    m1.readLE (z.sp-8) 8 = n.derived ∧ adrs m1 (z.sp+n.off) = prf z i := by
  have lo := e.min
  have ii := f.lt
  have := g.hashes.1
  obtain ⟨tr,kp⟩ := e.bounds
  rw [mem]
  unfold secret
  refine ⟨?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [localWrites];intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self];omega
  · simp only [adrs,prf,Args.address,Spec.Adrs.setTypeAndClear,Spec.FORS_PRF,Spec.Adrs.mk.injEq]
    repeat' apply And.intro
    all_goals
      repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
      all_goals omega

theorem localCore (f : MemFrame m m1 (localWrites n z.sp)) : MemFrame m m1 (core n z h) :=
  f.mono (by simp [localWrites,core,N.tmp,N.save,room];intros;omega)

theorem derived (g : Layout n) (build : First n) (hash : Hash.Code n.one)
    (fam : p.family = .shake) (w : p.n=n.n) (e : Env n z 0 s.mem) (fit : fits i 0)
    (pc : s.rip = BitVec.ofNat 64 n.leaf) (r : Branch z s i 0) :
    ReachesRet image (BitVec.ofNat 64 n.derived) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ regs z t ∧ t.regs 12 = BitVec.ofNat 64 (z.sp+n.tmp) ∧
      MemFrame s.mem t.mem (localWrites n z.sp) ∧
      outBytes t.mem (z.sp+n.tmp) n.n =
        Spec.forsSkGen p (outBytes s.mem z.sk n.n) (outBytes s.mem z.pk n.n) z.address i := by
  have lo := e.min
  have top := e.hi
  have fr : n.frame=n.tmp+n.n+56 := rfl
  have sub : n.tmp=n.off+64 := rfl
  obtain ⟨bt,bk⟩ := e.bounds
  refine bind (build z s i pc r (by omega) top fit.lt bk bt (e.wr (by unfold room;omega) (by omega))) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,t1,k,h12,mt⟩
  obtain ⟨f,ra,adr⟩ := secretFacts g e fit mt
  have fi := narrow (localCore (h:=0) (z:=z) f)
  have et := e.pass fi rt
  refine (hash.call g.one.1 t z.sp (z.sp+n.tmp) z.pk (z.sp+n.off) z.sk z.sk n.derived
    tp t4 t7 t6 t2 t1 (by rw [g.one.2];simp) ra g.hashes.1 lo e.al (by omega) (by omega)
    et.hashWr (et.wr (by omega) (by omega)) et.constants et.pkSlice
    (et.slice (by omega) (by omega)) et.skSlice et.skSlice).mono ?_
  rintro u ⟨u4,sv,fu,val⟩
  refine ⟨u4,k.pass sv,sv.r12.trans h12,f.trans fu (by simp [localWrites];intros;omega),?_⟩
  rw [val,Hash.message,adr,Hash.extra,g.one.1,g.one.2,ite_eq_right (by decide : false≠true),
    (e.same fi).1,(e.same fi).2]
  simp only [Spec.forsSkGen,Spec.PRF,fam,w,prf,Args.address]

end Node
end HarnessX86.Process
