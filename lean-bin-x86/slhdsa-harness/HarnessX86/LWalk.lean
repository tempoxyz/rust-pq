import HarnessX86.LSaved
import HarnessX86.LVariable
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Recover
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Recovery (Args)
variable {pk msg sig : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b first last : Nat}
  {z : Args} {ds : List Nat}
variable {r : Shape}

theorem walk (h : Real r) (e : Env r z s.mem pk) (bk : Book r z s.mem)
    (v : ListAt r z s.mem ptr ds) (pc : s.rip=BitVec.ofNat 64 r.digit)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : early r z s) :
    ReachesRet image (BitVec.ofNat 64 r.after) s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ toHash r z u ∧ Saved r z u.mem ∧
      MemFrame s.mem u.mem (work r z) ∧ transformed r z u.mem pk ds := by
  have l := layout h
  have lo := e.lo
  have hi := e.hi
  have fr := l.dist
  have sz := l.fits
  have vb : r.vec+24=r.buf := rfl
  have d := v.hi
  have top : cursor<2^47 := by decide
  have bd := bounds.2.2
  refine chain (prepare h e bk v pc h4 g) ?_
  rintro t tp ⟨rt,bt,lt,vt,ft,files⟩
  have et := e.keep l ft
  refine chain (batch h t z ptr tp rt e.layer e.tree e.seedTop (by omega) (by omega) hi
    (et.wr (by omega) (by omega)) et.ctx vt.pointer vt.len) ?_
  rintro w wp ⟨w4,w7,w6,w2,w1,w8,w9,mw,wh⟩
  let b := {t with mem:=saveTree r z t.mem}
  obtain ⟨fb,keep⟩ := save h bt lt
  have eb := et.keep l (fb.mono (by simp [work];intros;omega))
  have vd := vt.pass fb (by simp) (by simp;omega)
  refine (runDigits (s:=b) l eb vd wp w4 w7 w6 w2 w1 w8 w9 mw).mono ?_
  rintro u ⟨u4,gu,fu,out⟩
  have c := fb.trans fu (rs'' := work r z) (by simp [work];intros;omega)
  refine ⟨u4,toHash.pass h wh gu,Saved.pass h keep fu (by simp;omega),
    ft.trans c (fun _ _ o => ⟨o,o⟩),?_⟩
  intro j hj
  rw [out j hj,origin_eq l et c hj]
  have vv : outBytes b.mem (here r z j) 64=piece r z t.mem j :=
    (chunkFrame l hj fb (by simp;omega)).trans (files j hj)
  rw [vv]

end Sha.Recover
end HarnessX86.Process
