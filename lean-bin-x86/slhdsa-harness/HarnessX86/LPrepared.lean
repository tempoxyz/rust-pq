import HarnessX86.LReady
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

def rows (r : Shape) (z : Args) (m : Memory) :=
  ∀ j,j<r.l → outBytes m (here r z j) 64=piece r z m j

theorem positions (h : Real r) :
    40≤r.vec ∧ (r.n≠16 →
      8≤(if r.n=24 then 32 else 16) ∧ (if r.n=24 then 32 else 16)+8≤r.vec ∧
      8≤(if r.n=24 then 16 else 32) ∧ (if r.n=24 then 16 else 32)+8≤r.vec ∧
      r.ht+4≤(if r.n=24 then 16 else 32) ∧
      ((if r.n=24 then 16 else 32)+8≤r.dst ∨ r.dst+8≤(if r.n=24 then 16 else 32))) := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

theorem lengths.pass (h : Real r) (b : lengths r z m) (f : MemFrame m m1 rs)
    (o : Outside (z.sp+8) (r.vec-8) rs) : lengths r z m1 := by
  intro n
  obtain ⟨a,_,_⟩ := (positions h).2 n
  have := ((positions h).2 n).2.1
  exact (f.readLE _ _ (o.of_sub (by omega) (by omega))).trans (b n)

theorem prepare (h : Real r) (e : Env r z s.mem pk) (bk : Book r z s.mem)
    (v : ListAt r z s.mem ptr ds) (pc : s.rip=BitVec.ofNat 64 r.digit)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (g : early r z s) :
    ReachesRet image (BitVec.ofNat 64 r.done) s fun t =>
      loading r z t r.l ∧ Book r z t.mem ∧ lengths r z t.mem ∧ ListAt r z t.mem ptr ds ∧
      MemFrame s.mem t.mem (work r z) ∧ rows r z t.mem := by
  have l := layout h
  have lo := e.lo
  have fr := l.dist
  have sz := l.fits
  have vb : r.vec+24=r.buf := rfl
  have p : 0<r.l := l.known.shape.pos
  have cap : r.l≤67 := l.known.shape.cap
  have c := l.apart
  have top := bounds.2.2
  have ne := e.sigAway
  refine chain (ready h e bk v pc h4 g) ?_
  rintro t tp ⟨rt,bt,lt,vt,ft⟩
  refine (populate h r.l p (i:=0) (Nat.zero_add _) (e.keep l ft) tp rt).mono ?_
  rintro u ⟨ru,fu,out⟩
  have d := vt.hi
  refine ⟨ru,bt.pass fu ?_ ?_,lengths.pass h lt fu ?_,vt.pass fu ?_ ?_,ft.trans fu ?_,?_⟩
  · simp [here];omega
  · simp [here];omega
  · simp [here];omega
  · simp [here];omega
  · simp [here];omega
  · simp [here,work];intros;omega
  intro j hj
  have := (scaled l e.height.2 hj).2
  rw [out j (by omega) hj,piece,piece,bytes_frame fu _ _ (by simp [here,source];omega)]

end Sha.Recover
end HarnessX86.Process
