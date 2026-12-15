import HarnessX86.YLeaf
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

def Result (c : Code) (p : Spec.Params) (z : Args) (pk : Bytes) (s t : State) (i h : Nat) :=
  t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (result c z h) ∧
  outBytes t.mem z.d c.size=outcome p c z s.mem pk i h

theorem base (g : known c) (hp : Keys.Params p c.w.q)
    (e : Env c z 0 s.mem) (cache : Seed.Cached s.mem z.seed c.size pk)
    (pc : s.rip=BitVec.ofNat 64 c.leaf) (r : In c z s i 0) (hi : fits i 0) :
    ReachesRet image (BitVec.ofNat 64 c.epilogue) s fun t => Result c p z pk s t i 0 := by
  have l := layout g
  have lo := e.lo
  have top := e.top
  have ne := e.dest
  have ct := e.pkLo
  have sk := e.skAway
  have adr := l.header
  have ff : c.frame=c.localSz+56 := rfl
  have high := hi.lt
  have low : room 0=9440 := rfl
  refine chain (leafCode g z s i pc r (by omega) (by omega) high e.layer e.tree
    (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,tr,mt⟩
  let x := {s with mem:=leafMem s.mem (z.sp+c.adr) z i}
  obtain ⟨f,b⟩ := leafMem_ok s.mem (z.sp+c.adr) z i e.layer e.tree high
  have fm : MemFrame s.mem x.mem [(z.sp+c.adr,z.sp+c.adr+28)] := f
  have ex := e.pass fm (by simp;omega)
  have sz : c.w.q.n=c.size := rfl
  have ok : Keys.Room c.w.q (c.leafArgs z) x.mem c.size 9432 0 := by
    refine ⟨?_,?_,e.al,e.hi,e.skHi,e.pkHi,?_,?_,?_,?_,?_,ex.write,ex.skRead,
      ex.pkRead,accessible_read_of_write _ (ex.wr ?_ ?_),ex.wr ?_ ?_,ex.const⟩ <;>
      simp only [Code.leafArgs] <;> omega
  refine (Plus.call l.exec hp x t (c.leafArgs z) ok tp t4 tr
    (cache.pass fm (by simp;omega)) l.ret mt).mono ?_
  rintro u ⟨u4,_,fu,out⟩
  refine ⟨u4,fm.trans fu (by simp [result,Code.leafArgs,sz];intros;omega),?_⟩
  have key : adrs x.mem (z.sp+c.adr)={z.addr.setTypeAndClear Spec.WOTS_HASH with keypair:=i} := b
  simp only [Code.leafArgs,sz] at out
  rw [bytes_frame fm _ _ (by simp;omega),key] at out
  rw [outcome,Spec.xmssNode];exact out

theorem wrap (g : known c) (go :
    ∀ (s : State) (z : Args) (i : Nat) (pk : Bytes), Env c z h s.mem →
      Seed.Cached s.mem z.seed c.size pk → s.rip=BitVec.ofNat 64 (if h=0 then c.leaf else c.body) →
      In c z s i h → fits i h → h<2^32 → s.mem.readLE (z.sp+c.frame) 4=z.layer →
      ReachesRet image (BitVec.ofNat 64 c.epilogue) s fun t => Result c p z pk s t i h) :
    Correct c p h := by
  intro s z i ret pk e b pc h4 r f hh a ra hr
  have lo := e.lo
  have d := e.dest
  have sk := e.skAway
  have ct := e.pkLo
  have ff : c.frame=c.localSz+56 := rfl
  have hi := e.top
  refine chain ((edges g).1 z s i h pc h4 r hi hh e.layer (e.wr (by omega) (by omega)) a) ?_
  rintro t tp ⟨tr,mt⟩
  have ft : MemFrame s.mem t.mem [(z.sp+c.localSz,z.sp+c.localSz+48)] := by
    rw [mt];exact spill_frame _ _ _
  have slotsT : slots s t.mem (z.sp+c.localSz) pushes := by rw [mt];exact spill_ok _ _ _
  refine chain (go t z i pk (e.pass ft (by simp;omega)) (b.pass ft (by simp;omega)) tp tr f hh
    ((ft.readLE _ _ (by simp;omega)).trans a)) ?_
  rintro u up ⟨u4,fu,val⟩
  have joined : MemFrame s.mem u.mem (fullFrame c z h) := ft.trans fu
    (by simp [fullFrame,result];intros;omega)
  refine ((edges g).2 s u z.sp ret up u4 (by omega) hr
    ((joined.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    (slotsT.frame fu (by simp [result,pushes];omega))
    ((joined.readLE _ _ (by simp [fullFrame];omega)).trans ra)).mono ?_
  rintro y ⟨y4,sy,my⟩
  unfold outcome at val
  rw [bytes_frame ft _ _ (by simp;omega)] at val
  rw [my]
  exact ⟨y4,sy,joined,val⟩

end Sha.Tree
end HarnessX86.Process
