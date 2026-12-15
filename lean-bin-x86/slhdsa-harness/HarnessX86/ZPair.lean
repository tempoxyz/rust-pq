import HarnessX86.ZForm
import HarnessX86.ZDuplicate
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

variable {T L : Nat}

def addrArea (v : Z) (sp : Nat) := [(sp+v.s.ad,sp+v.s.ad+28),
  (sp+v.s.pk,sp+v.s.pk+v.n),(sp+v.s.ad2,sp+v.s.ad2+32)]

structure Pair (v : Z) (sp T L : Nat) (m : Memory) : Prop where
  tree : m.readLE (sp+v.s.ad) 8=T
  kind : m.readLE (sp+v.s.ad+8) 8=0x300000000
  leaf : m.readLE (sp+v.s.ad+16) 4=L

theorem Pair.pass (e : Pair v sp T L m) (f : MemFrame m m1 rs)
    (h : Outside (sp+v.s.ad) 20 rs) : Pair v sp T L m1 :=
  ⟨(f.readLE _ _ (h.of_sub (by omega) (by omega))).trans e.tree,
    (f.readLE _ _ (h.of_sub (by omega) (by omega))).trans e.kind,
    (f.readLE _ _ (h.of_sub (by omega) (by omega))).trans e.leaf⟩

theorem setAddr (ht : T<2^64) (hl : L<2^32) :
    MemFrame m (address v m sp T L) [(sp+v.s.ad,sp+v.s.ad+28)] ∧
    Pair v sp T L (address v m sp T L) := by
  constructor
  · unfold address
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · constructor <;> unfold address
    all_goals repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals omega

theorem copyAddress (g : Pair v sp T L m) (ht : T<2^64) (hl : L<2^32)
    (mw : m1=duplicate v m sp) :
    MemFrame m m1 [(sp+v.s.ad2,sp+v.s.ad2+32)] ∧
    m1.readLE (sp+v.s.ad2) 8=T ∧ m1.readLE (sp+v.s.ad2+8) 8=0x300000000 ∧
    m1.readLE (sp+v.s.ad2+16) 4=L := by
  rw [mw,duplicate]
  refine ⟨?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  all_goals repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
  all_goals simp only [g.tree,g.kind,g.leaf] <;> omega

structure Shape (v : Z) : Prop where
  vals : v.s.ad+28≤v.s.save ∧ v.s.ad2+32≤v.s.save ∧ v.s.pk+v.n≤v.s.save
  places : ∀ sp,
    Outside (sp+v.s.ad) 20 [(sp+v.s.pk,sp+v.s.pk+v.n),(sp+v.s.ad2,sp+v.s.ad2+32)] ∧
    Outside (sp+v.s.pk) v.n [(sp+v.s.ad2,sp+v.s.ad2+32)] ∧
    Outside (sp+v.s.k) 8 (addrArea v sp) ∧ Outside (sp+v.s.a) 8 (addrArea v sp)

macro "prf_shape" : tactic => `(tactic| (
  refine ⟨by decide,?_⟩
  intro sp; simp [addrArea] <;> omega))

theorem shape16 : Shape z16 := by prf_shape
theorem shape24 : Shape z24 := by prf_shape
theorem shape32 : Shape z32 := by prf_shape

theorem assembledAddrs (g : Shape v) (lo : bssEnd≤sp) (pb : v.pub+v.n≤bssEnd)
    (ht : T<2^64) (hl : L<2^32)
    (mt : m1=copyMem (address v m sp T L) (sp+v.s.pk) v.pub v.n)
    (mu : m2=duplicate v m1 sp) :
    MemFrame m m2 (addrArea v sp) ∧ Pair v sp T L m2 ∧
    outBytes m2 (sp+v.s.pk) v.n=outBytes m v.pub v.n ∧
    m2.readLE (sp+v.s.ad2) 8=T ∧ m2.readLE (sp+v.s.ad2+8) 8=0x300000000 ∧
    m2.readLE (sp+v.s.ad2+16) 4=L := by
  obtain ⟨ad,pub,_⟩ := g.places sp
  obtain ⟨f,a⟩ := setAddr (m:=m) (v:=v) (sp:=sp) ht hl
  have ft : MemFrame (address v m sp T L) m1 [(sp+v.s.pk,sp+v.s.pk+v.n)] := by rw [mt];exact copy_frame ..
  have t := a.pass ft ⟨ad.1,trivial⟩
  obtain ⟨fu,pr⟩ := copyAddress t ht hl mu
  have gf := ft.trans fu (rs'':=[(sp+v.s.pk,sp+v.s.pk+v.n),(sp+v.s.ad2,sp+v.s.ad2+32)]) (by simp)
  refine ⟨f.trans gf (by simp [addrArea] <;> intros <;> omega),t.pass fu ad.2,?_,pr⟩
  rw [bytes_frame fu _ _ pub,mt,copy_out,bytes_frame f _ _ (by simp;omega)]

end PrfMsg
end HarnessX86.Process
