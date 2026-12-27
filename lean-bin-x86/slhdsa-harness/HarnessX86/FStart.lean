import HarnessX86.FIndex
import HarnessX86.FTimes
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

structure AtHead (f : F) (z : Args) (s : State) (i : Nat) : Prop extends Core f z s where
  counter : s.regs 2 = BitVec.ofNat 64 i

def Start (f : F) (pc : Nat) : Prop := ∀ (s : State) (z : Args) (ptr i : Nat) (ds : List Nat),
  Env f z s.mem ptr ds → s.rip = BitVec.ofNat 64 f.head → AtHead f z s i → i < z.k →
    ReachesRet image (BitVec.ofNat 64 pc) s fun t =>
      AtHead f z t i ∧ t.regs 15 = BitVec.ofNat 64 (index i z.a ds[i]!) ∧
      t.regs 1 = BitVec.ofNat 64 (offset i z.a) ∧ t.mem = s.mem

theorem Env.digit (v : Env f z m ptr ds) (lt : i < z.k) :
    index i z.a ds[i]! < 2^32 ∧ m.readLE (ptr+4*i) 4 = ds[i]! := by
  have := v.len
  have := v.space.k
  have inRange : i < ds.length := by omega
  rw [getElem!_pos ds i inRange]
  exact ⟨indexBound _ _ _ v.space.a.2 (by omega) (v.small _ (List.getElem_mem inRange)),v.values i inRange⟩

theorem startOf {a b : Nat} (l : Layout f) (n : IndexStep f a) (r : Times f a b) : Start f b := by
  intro s z ptr i ds v hp h il
  have e := v.space
  have w := v.book.table
  have := e.k
  have := v.len
  have := e.hi
  have := e.lo
  have := v.below
  have := BaseB.bot.2.2
  have fr : f.frame=f.acc+264 := rfl
  have hi : i < ds.length := by omega
  have bd := v.small _ (List.getElem_mem hi)
  have sz := (cut e il).2.1
  refine chain (n s z.sp ptr i z.a ds[i]! hp h.stack h.counter (by omega) e.a.1 e.a.2
    (by rw [getElem!_pos ds i hi];exact bd) (by omega) (by omega) (e.wr (by omega) (by omega))
    (accessible_mono _ v.read (by omega) (by omega)) w.bits w.pointer (v.digit il).2) ?_
  rintro t tp ⟨kt,t15,t2,mt⟩
  have ct := h.toCore.pass l kt (Or.inr rfl)
  refine (r t z.sp i z.a tp ct.stack (t2.trans h.counter) (by omega) e.a.2 sz
    (by omega) (by rw [mt];exact e.wr (by omega) (by omega)) (by rw [mt];exact w.stride)).mono ?_
  rintro u ⟨su,u4,u2,u1,mu⟩
  exact ⟨⟨ct.saved l su (u4.trans ct.stack),u2.trans (t2.trans h.counter)⟩,
    su.r15.trans t15,u1,mu.trans mt⟩

end Forest
end HarnessX86.Process
