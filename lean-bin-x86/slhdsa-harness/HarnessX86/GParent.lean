import HarnessX86.GConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

structure Parent (r : Row) (sp : Nat) (m : Memory) (sk prf pk : Bytes) : Prop where
  secret : outBytes m (sp+r.k.frame) r.k.n = sk
  prf : outBytes m (src+r.k.n) r.k.n = prf
  pubkey : outBytes m (src+2*r.k.n) r.k.n = pk
  b : m.readLE (sp+r.k.frame-56) 8 = sp+r.k.gap
  c : m.readLE (sp+r.k.frame-32) 8 = sp+r.k.gap+128
  ra : m.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet
  ret : m.readLE (sp+r.k.gap-8) 8 = r.apiRet

theorem Parent.pass (a : Parent r sp m sk prf pk) (d : Shape r.k) (f : MemFrame m m' rs)
    (low : Outside src 96 rs) (upper : Outside (sp+r.k.frame-56) (r.k.gap-(r.k.frame-56)) rs) :
    Parent r sp m' sk prf pk := by
  have x := d.gap
  have l := d.slots
  have u := d.size
  exact ⟨(bytes_frame f _ _ (upper.of_sub (by omega) (by omega))).trans a.secret,
    (bytes_frame f _ _ (low.of_sub (by omega) (by omega))).trans a.prf,
    (bytes_frame f _ _ (low.of_sub (by omega) (by omega))).trans a.pubkey,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.b,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.c,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.ra,
    (f.readLE _ _ (upper.of_sub (by omega) (by omega))).trans a.ret⟩

structure Outer (r : Row) (sp : Nat) (m : Memory) (sk prf pk : Bytes) : Prop where
  inputs : Data r.k m sk prf pk
  secret : outBytes m (sp+r.k.frame) r.k.n = sk
  ra : m.readLE (sp+r.k.frame-8) 8 = r.k.wrapRet
  ret : m.readLE (sp+r.k.gap-8) 8 = r.apiRet

theorem outer (d : Shape r.k) (q : Valid r) (e : Space r.k sp m)
    (a : Data r.k m sk prf pk) (eq : m' = apiMem r m sp) :
    Outer r sp m' sk prf pk ∧ MemFrame m m' [(sp+r.k.frame-8,sp+r.k.gap+192)] := by
  have x := d.gap
  have l := d.slots
  have u := d.size
  have lo : src+96 ≤ sp-12160 := by have := e.lo;unfold bssEnd inputBase inputSize at this;unfold src;omega
  have f : MemFrame m m' [(sp+r.k.frame-8,sp+r.k.gap+192)] := by
    rw [eq,apiMem]
    unfold initOut
    split <;> repeat' apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    all_goals exact MemFrame.refl _ _
  refine ⟨⟨⟨by rw [bytes_frame f _ _ (by simp;omega),a.first],
    by rw [bytes_frame f _ _ (by simp;omega),a.second],
    by rw [bytes_frame f _ _ (by simp;omega),a.third]⟩,?_,?_,?_⟩,f⟩
  · rw [eq,apiMem,out_stable _ _ _ _ _ _ (by omega),out_store,out_read,a.first]
  · have := d.live
    rw [eq,apiMem,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · have := q.pc
    rw [eq,apiMem,readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]


end Sha.Gen
end HarnessX86.Process
