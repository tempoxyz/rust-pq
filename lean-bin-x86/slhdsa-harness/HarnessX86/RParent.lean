import HarnessX86.RBranch
import HarnessX86.RPathEnv
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}
variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

theorem enterParent (g : WalkLayout r) (l : Layout r) (h : Child r)
    (e : PathEnv r z s.mem) (pc : s.rip = BitVec.ofNat 64 r.climb) (v : walk r z s i j)
    (hi : i < z.hp) (hj : j < 2^32) (p : Spec.Params) (prof : Profile r p) :
    ReachesRet image (BitVec.ofNat 64 r.after) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ pending r z t i j ∧ MemFrame s.mem t.mem (trail r z.sp) ∧
      outBytes t.mem (z.sp+r.buffer) r.n =
        Spec.H p (seedBytes r z s.mem) {treeAdr z with word2:=i+1,word3:=j/2}
          (Auth.pair j (outBytes s.mem (z.sp+r.tmp) r.n) (outBytes s.mem (sibling r z i) r.n)) := by
  have u := e.space
  have lo := u.lo
  have top := u.hi
  have a := g.node
  have d := g.buffer
  have tmp := l.tmp
  have up := e.limit
  have bs : 0x230000 ≤ bssEnd := by decide
  have fr : r.frame = r.acc+264 := rfl
  have b := e.slice hi
  have sb := e.sep
  have endB := e.other hi
  have sb' : z.sig ≤ sibling r z i := by unfold sibling;omega
  have sk := u.seedApart
  refine bind (h s z i j pc v e.pts e.len e.sigLoc hi up hj u.layer u.tree e.top (by omega)
    top (u.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨pt,t4,t7,t6,t2,t1,t8,mt⟩
  obtain ⟨ft,ra,adr⟩ := nodeFacts g u (by omega) hj mt
  have t0 : Hash.Slice s.mem z.sp (z.sp+r.tmp) r.n :=
    ⟨by omega,by omega,u.rd (by omega) (by omega)⟩
  have tt := t0.pass ft
  have bt := b.pass ft
  refine (g.code.call l.width t z.sp (z.sp+r.buffer) z.seed (z.sp+r.node)
    (paired j (z.sp+r.tmp) (sibling r z i)) (paired j (sibling r z i) (z.sp+r.tmp)) r.after
    tp t4 t7 t6 t2 t1 (fun _ => t8) ra g.after (by omega) u.align (by omega) (by omega)
    ((ft.accessible _ _ _).trans (u.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans (u.wr (by omega) (by omega))) (u.const.frame ft rt (by simp;omega))
    ⟨u.seedTop,by omega,(ft.accessible _ _ _).trans u.seed⟩
    ⟨by omega,by omega,(ft.accessible _ _ _).trans (u.rd (by omega) (by omega))⟩
    (chooseSlice tt bt) (chooseSlice bt tt)).mono ?_
  rintro w ⟨w4,sw,fw,out⟩
  refine ⟨w4,pt.pass sw,ft.trans fw (by simp [trail];intros;omega),out.trans ?_⟩
  have ox := bytes_frame ft (z.sp+r.tmp) r.n (by simp;omega)
  have oy := bytes_frame ft (sibling r z i) r.n (by simp;omega)
  have seed := bytes_frame ft z.seed r.n (by simp;omega)
  simp only [Hash.message,Hash.extra,Spec.H,prof.family,prof.width,l.width,adr,g.two,ite_true,seedBytes,seed]
  unfold paired Auth.pair
  split <;> rw [ox,oy]

end Recovery
end HarnessX86.Process
