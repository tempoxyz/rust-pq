import HarnessX86.MGReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

def Init (wide : Bool) (s0 : State) (m t : Memory) (sp seed d want origin : Nat) :=
  MemFrame m t [(sp,sp+lowSize wide+48)] ∧ slots s0 t (sp+lowSize wide) pushes ∧
  t.readLE (sp+64) 8=seed ∧ t.readLE (sp+24) 8=want ∧ t.readLE (sp+destSlot wide) 8=d ∧
  Vec t (sp+acc wide) 1 0 origin []

theorem init32 (s0 : State) (sp seed d want origin : Nat)
    (sl : slots s0 m (sp+408) pushes) (sm : seed<2^47)
    (l : m.readLE (sp+24) 8=want) (dd : m.readLE (sp+104) 8=d) :
    Init false s0 m (first32 m sp seed) sp seed d want origin := by
  obtain ⟨f,v⟩ := Scratch.init m (sp+80) origin
  have g := memFrame_writeLE' (Scratch.vacant m (sp+80)) (sp+64) 8 seed
  have a : MemFrame m (first32 m sp seed) [(sp+64,sp+104)] := f.trans g (by simp;intros;omega)
  refine ⟨a.mono (by simp [lowSize];intros;omega),sl.frame a (by simp [pushes]),?_,
    (a.readLE _ _ (by simp)).trans l,(a.readLE _ _ (by simp [destSlot])).trans dd,
    v.frame g (by simp) (by simp <;> omega)⟩
  rw [first32,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem init64 (s : State) (sp seed d want origin : Nat)
    (sm : seed<2^47) (dm : d+24≤2^47) (sz : want≤64) :
    Init true s s.mem (first64 s sp seed d want) sp seed d want origin := by
  obtain ⟨f,v⟩ := Scratch.init (spill s (sp+136) pushes) (sp+32) origin
  have g : MemFrame (Scratch.vacant (spill s (sp+136) pushes) (sp+32)) (first64 s sp seed d want)
      [(sp+56,sp+72),(sp+24,sp+32)] := by
    unfold first64
    iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have a := f.trans g (rs'':=[(sp+24,sp+72)]) (by simp;intros;omega)
  refine ⟨(spill_frame s (sp+136) pushes).trans a (by simp [pushes,lowSize];intros;omega),
    (spill_ok _ _ _).frame a (by simp [pushes,lowSize]),?_,?_,?_,v.frame g (by simp) (by simp <;> omega)⟩ <;>
    simp (disch:=omega) only [first64,destSlot,ite_true,readLE_writeLE_disjoint,readLE_writeLE_self,
      Nat.mod_eq_of_lt (show seed<256^8 by omega),Nat.mod_eq_of_lt (show d<256^8 by omega),
      Nat.mod_eq_of_lt (show want<256^8 by omega)]

def Complete (wide : Bool) (s0 s : State) (sp d origin want ret : Nat) (xs : Bytes) :=
  ReachesRet image (BitVec.ofNat 64 ret) s fun u =>
    u.regs 4=BitVec.ofNat 64 (sp+frame wide) ∧ saved s0 u ∧ MemFrame s.mem u.mem (effect wide sp d origin) ∧
    ∃ off,origin≤off ∧ off+want≤origin+4096 ∧ Pool u.mem (off+want) ∧
      Vec u.mem d (Arena.base+off) want (off+want) (Spec.mgf1 (sha wide) (width wide) xs want)

theorem complete (s0 : State) (e : Scratch.Space sp (frame wide) s.mem) (p : Pool s.mem origin)
    (b : Bounds sp seed len origin) (val0 : outBytes s.mem seed len=xs)
    (wi : 8≤want) (hw : want≤64) (lb : sp+frame wide≤d) (hd : d+24≤2^47)
    (wd : s.mem.accessible d 24 true) (ra : s.mem.readLE (sp+lowSize wide+48) 8=ret)
    (hr : ret<2^47)
    (go : ReachesRet image (BitVec.ofNat 64 (header wide)) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ track wide t len 0 ∧ Init wide s0 s.mem t.mem sp seed d want origin) :
    Complete wide s0 s sp d origin want ret xs := by
  have lo := e.low
  have hi := e.high
  have w : top wide≤lowSize wide := by cases wide <;> decide
  have fr : frame wide=lowSize wide+56 := rfl
  have bnd := b.seedHi
  have c := b.budget
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain go ?_
  rintro t tp ⟨t4,g,f,sl,addr,l,dd,v⟩
  obtain ⟨et,pt⟩ := e.zone f (by simp;omega) p (by simp;omega)
  have eu : Inputs wide sp seed len origin t.mem xs :=
    ⟨⟨lo,by omega,e.align,et.wr (by omega) (by omega),et.rom⟩,b,addr,(bytes_frame f _ _ (by simp;omega)).trans val0⟩
  refine chain (generate eu pt tp t4 g v l wi hw dd (by omega) hd ((f.accessible _ _ _).trans wd)) ?_
  rintro u up ⟨u4,fu,res⟩
  have k := f.trans fu (rs'':=effect wide sp d origin) (by simp [effect,outcome];intros;omega)
  refine (restoreFrame wide s0 u sp ret up u4 hi hr ((k.accessible _ _ _).trans
    (e.wr (by omega) (by omega))) (sl.frame fu (by simp [outcome,pushes];omega))
    ((k.readLE _ _ (by simp [effect];omega)).trans ra)).mono ?_
  rintro a ⟨a4,ga,ma⟩
  rw [ma]
  exact ⟨a4,ga,k,res⟩


end Sha.Mgf
end HarnessX86.Process
