import HarnessX86.LAddress
import HarnessX86.LValue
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

theorem format (h : Real r) : ∃ w, Thash.Real w ∧ w.q=r.q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨Thash.u16,Or.inl rfl,rfl⟩
  · exact ⟨Thash.u24,Or.inr (Or.inl rfl),rfl⟩
  · exact ⟨Thash.u32,Or.inr (Or.inr rfl),rfl⟩

def hashFrame (r : Shape) (z : Args) :=
  [(z.sp-3880,z.sp),(z.sp+r.adr,z.sp+r.adr+28),(z.sp+r.node,z.sp+r.node+r.n)]

theorem hashSaved (h : Real r) (b : Saved r z m) (f : MemFrame m m1 (hashFrame r z)) :
    Saved r z m1 := by
  refine ⟨b.book.pass f ?_ ?_,fun n => (f.readLE _ _ ?_).trans (b.len n),
    fun n => (f.readLE _ _ ?_).trans (b.tr n)⟩
  all_goals rcases h with rfl|rfl|rfl
  all_goals try (exfalso;apply_assumption <;> rfl)
  all_goals simp [hashFrame,l16,l24,l32,Shape.n,Keys.Variant.n,Keys.q16,Keys.q24,Keys.q32,
      Portable.b16,Portable.b24,Portable.b32] <;> omega

theorem compress (h : Real r) (hp : Params p r) (e : Env r z s.mem pk)
    (pc : t.rip=BitVec.ofNat 64 r.q.thash) (h4 : t.regs 4=BitVec.ofNat 64 (z.sp-8))
    (gs : Thash.argRegs (hashArgs r z) t) (mt : t.mem=(addressMem s.mem (z.sp+r.adr) z).writeLE (z.sp-8) 8 r.climb)
    (lm : msg.length=r.n) (c : transformed r z s.mem pk (Digits.digits msg)) :
    ReachesRet image (BitVec.ofNat 64 r.climb) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ saved t u ∧
      MemFrame s.mem u.mem (hashFrame r z) ∧ outBytes u.mem (z.sp+r.node) r.n=recoverWots r z s.mem p msg pk := by
  have l := layout h
  obtain ⟨w,vw,q⟩ := format h
  have lo := e.lo
  have hi := e.hi
  have dist := l.dist
  have fits := l.fits
  have inside := l.inside
  have safe := l.safe
  have rom : 0x227db0≤bssEnd := by decide
  have sm : r.n≤32 := l.known.shape.small
  have sb := e.seedAway
  let x := {s with mem:=addressMem s.mem (z.sp+r.adr) z}
  obtain ⟨f,ad⟩ := addrFacts s.mem (z.sp+r.adr) z e.layer e.tree e.kp
  have fx : MemFrame s.mem x.mem (work r z) := f.mono (by simp [work];intros;omega)
  have ex := e.keep l fx
  have room : Keys.Room w.q (hashArgs r z) x.mem w.q.n 3880 0 := by
    rw [q]
    refine ⟨?_,?_,e.align,?_,?_,e.seedTop,?_,?_,?_,?_,?_,ex.wr ?_ ?_,ex.rd ?_ ?_,
      ex.seedRd,ex.rd ?_ ?_,ex.wr ?_ ?_,ex.const⟩ <;> simp only [hashArgs,← show r.n=r.q.n from rfl] <;> omega
  have arg := Thash.call vw (p:=p) (by rw [q];exact hp.toParams) x t (hashArgs r z) room
    (by simp [hashArgs];omega) (by simp [hashArgs]) (ex.rd (by simp [hashArgs];omega) (by simp [hashArgs];omega))
    (by rw [q];exact pc) h4 gs (pk:=pk) (by rw [q];exact ex.cached) l.climb mt
  rw [q] at arg
  refine arg.mono ?_
  rintro u ⟨u4,g,fu,out⟩
  unfold Thash.get at out
  rw [q] at out
  change outBytes u.mem (z.sp+r.node) r.n=Spec.T p pk (adrs (addressMem s.mem (z.sp+r.adr) z) (z.sp+r.adr))
    (Thash.values x.mem (z.sp+r.buf) r.n 0 r.l) at out
  have cx : transformed r z x.mem pk (Digits.digits msg) := by
    intro j hj
    rw [show outBytes x.mem (here r z j) 64=outBytes s.mem (here r z j) 64 from
      chunkFrame l hj f (by simp;omega),origin_eq l e fx hj,c j hj]
  rw [ad,get_eq l hp e.height.2 e.cached.len lm cx] at out
  unfold recoverWots firstPart signature at out
  rw [bytes_frame fx _ _ (e.sigOut l)] at out
  exact ⟨u4,g,f.trans fu (by simp [hashFrame,hashArgs,Shape.n];intros;omega),out⟩

end Sha.Recover
end HarnessX86.Process
