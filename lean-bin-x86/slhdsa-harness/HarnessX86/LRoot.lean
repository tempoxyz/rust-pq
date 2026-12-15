import HarnessX86.LClimb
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

def root (p : Spec.Params) (r : Shape) (z : Args) (m : Memory) (a : Nat) (pk : Bytes) :=
  Spec.xmssPkFromSig p z.kp (signature r z m) (outBytes m a r.n) pk z.address

theorem rootEq (hp : Params p r) (ht : p.hp=z.hp) :
    root p r z m a pk=Spec.climb p (recoverWots r z m p (outBytes m a r.n) pk)
      z.kp z.kp (auth r z m) z.hp pk (Recovery.treeAdr z) := by
  have eq : r.sigLen z=r.l*r.n+z.hp*r.n := Nat.add_mul _ _ _
  have n : p.n=r.n := hp.n
  have c : p.len=r.l := hp.len
  simp only [root,Spec.xmssPkFromSig,recoverWots,firstPart,signature,c,n,ht,eq]
  rw [← out_drop _ _ _ _ (by omega),Nat.add_sub_cancel_left,
    List.take_of_length_le (show (outBytes m (z.sig+r.l*r.n) (z.hp*r.n)).length≤z.hp*r.n by simp only [out_len,Nat.le_refl])]
  rfl

theorem compute (h : Real r) (hp : Params p r) (ht : p.hp=z.hp) (e : Inputs r z s.mem pk off a)
    (pc : s.rip=BitVec.ofNat 64 r.pc) (gs : In r s z a) :
    ReachesRet image (BitVec.ofNat 64 r.finish) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.mem.readLE (z.sp+r.dst) 8=z.d ∧ keptAt r z s t.mem ∧
      MemFrame s.mem t.mem (inner r z off) ∧ (∃ last, off≤last ∧ last≤off+3072 ∧ Pool t.mem last) ∧
      node r z.sp t=root p r z s.mem a pk := by
  have l := layout h
  have lo := e.env.lo
  have fr := l.dist
  have o : Outside z.sig (r.sigLen z) (inner r z off) := by
    have := e.env.sigAway
    have := e.sig
    simp [inner];omega
  obtain ⟨bot,_,ce⟩ := bounds
  refine chain (wots h hp e pc gs) ?_
  rintro t tp ⟨t4,gt,bt,st,ft,⟨last,lb,ub,pool⟩,val⟩
  have et := e.env.outer ft e.seed
  refine chain (launch h et tp t4 gt bt) ?_
  rintro u up ⟨gu,nu,fu,bu⟩
  have eu := et.keep l fu
  have g := ft.trans fu (rs'' := inner r z off) (by simp [inner,work];intros;omega)
  have auth0 : auth r z u.mem=auth r z s.mem := by
    rw [Shape.sigLen,Nat.add_mul] at o
    exact bytes_frame g _ _ (o.of_sub (by omega) (by omega))
  have path := climb h hp eu up gu bu z.hp (Nat.le_refl _)
  simp only [ite_true] at path
  refine path.mono ?_
  rintro w ⟨gw,bw,fw,out⟩
  have ff := fu.trans (trailFits h fw) (rs'' := work r z) (fun _ _ o => ⟨o,o⟩)
  rw [nu,val,auth0,← rootEq hp ht] at out
  exact ⟨gw.1,bw.1,slots.frame st ff (by simp [work,Recovery.pushes]),
    ft.trans ff (by simp [work,inner];intros;omega),⟨last,lb,ub,
      pool.pass ff (by simp [work];omega) (by simp [work];omega)⟩,out⟩

end Sha.Recover
end HarnessX86.Process
