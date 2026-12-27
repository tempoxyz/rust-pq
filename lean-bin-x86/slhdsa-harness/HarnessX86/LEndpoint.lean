import HarnessX86.LCompress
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

/-- Steps from the vector-return address through the WOTS public-key hash. -/
theorem endpoint (h : Real r) (hp : Params p r) (e : Env r z s.mem pk) (bk : Book r z s.mem)
    (lm : msg.length=r.n) (v : ListAt r z s.mem ptr (Digits.digits msg)) (pc : s.rip=BitVec.ofNat 64 r.digit)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : early r z s) :
    ReachesRet image (BitVec.ofNat 64 r.climb) s fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ held r z u ∧ Saved r z u.mem ∧
      MemFrame s.mem u.mem (work r z) ∧ outBytes u.mem (z.sp+r.node) r.n=recoverWots r z s.mem p msg pk := by
  have l := layout h
  have lo := e.lo
  have hi := e.hi
  have fr := l.dist
  have sz := l.fits
  have ins := l.inside
  refine chain (walk h e bk v pc h4 g) ?_
  rintro t tp ⟨t4,tr,bt,ft,ct⟩
  have et := e.keep l ft
  refine chain (jump h t z tp t4 tr e.layer e.kp (by omega) hi (et.wr (by omega) (by omega)) et.tr) ?_
  rintro u up ⟨u4,ug,held0,mu⟩
  refine (compress h hp et up u4 ug mu lm ct).mono ?_
  rintro w ⟨w4,gw,fw,out⟩
  unfold recoverWots firstPart signature at out
  rw [bytes_frame ft _ _ (e.sigOut l)] at out
  exact ⟨w4,held.pass h held0 gw,hashSaved h bt fw,ft.trans fw (by simp [work,hashFrame];intros;omega),out⟩

theorem wots (h : Real r) (hp : Params p r) (e : Inputs r z s.mem pk off a)
    (pc : s.rip=BitVec.ofNat 64 r.pc) (rgs : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.climb) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ held r z t ∧ Saved r z t.mem ∧
      keptAt r z s t.mem ∧ MemFrame s.mem t.mem (inner r z off) ∧
      (∃ last, off≤last ∧ last≤off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem (z.sp+r.node) r.n=recoverWots r z s.mem p (outBytes s.mem a r.n) pk := by
  have l := layout h
  have lo := e.env.lo
  have fr := l.dist
  have ne := e.env.sigAway
  have o := e.sig
  obtain ⟨bot,_,ce⟩ := bounds
  refine chain (firstCall h e pc rgs) ?_
  rintro t tp ⟨t4,g,bt,st,ft,last,ptr,lb,ub,pool,v⟩
  refine (endpoint h hp (e.env.outer ft e.seed) bt (out_len ..) v tp t4 g).mono ?_
  rintro u ⟨u4,gu,bu,fu,out⟩
  unfold recoverWots firstPart signature at out
  rw [bytes_frame ft _ _ (by simp [inner];omega)] at out
  refine ⟨u4,gu,bu,slots.frame st fu ?_,ft.trans fu ?_,
    ⟨last,lb,ub,pool.pass fu ?_ ?_⟩,out⟩
  all_goals simp [work,inner,Recovery.pushes] <;> intros <;> omega

end Sha.Recover
end HarnessX86.Process
