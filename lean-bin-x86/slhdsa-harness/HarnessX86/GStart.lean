import HarnessX86.GCall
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

theorem wide {entry ret : Nat} (l : Shape k) (sz : k.n≠16)
    (a : First k entry ret) (f : Seed.Correct k.n entry) (z : Next k ret) (back : ret<2^47) :
    Start k := by
  intro s sp p pk e pc r dl dh hh eq
  have lo := e.min
  have hi := e.hi
  have size := l.size
  have gap := l.gap
  have slots := l.slots
  have ds : 0x227db0≤sp-1944 := by unfold src at lo;omega
  refine chain (a s sp p.d p.hp pc r dl dh hh (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,rt,mt⟩
  let x := {s with mem:=savedMem k s sp}
  have ft : MemFrame s.mem x.mem [(sp+k.frame-56,sp+k.frame-56+48)] := savedFrame _ _ _
  have ex := e.pass ft (by simp;omega)
  refine chain (seed_call f x t sp (sp+k.seed) (src+2*k.n) ret tp t4 t7 t6 mt ds (by omega) e.al back
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (ex.wr (by omega) (by omega)) (ex.wr (by omega) (by omega))
    (accessible_mono _ ex.input (by omega) (by omega)) ex.const) ?_
  rintro u up ⟨u4,gu,fu,b⟩
  rw [bytes_frame ft _ _ (by simp;omega),eq] at b
  have eu := ex.pass fu (by simp;omega)
  refine (z u sp p up u4 (rt.pass gu) dh hh (by omega) hi (eu.wr (by omega) (by omega))).mono ?_
  rintro y ⟨y4,yr,v,my⟩
  have last := memFrame_writeLE' u.mem sp 4 (p.d-1)
  refine ⟨y4,yr,v,_,my,fu.trans last ?_,?_,b.pass last (by simp;omega),by intro t;contradiction⟩
  · simp;intros;omega
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem start24 : Start g24 :=
  wide shape24 (by decide) first24 Seed.seed24 next24 (by decide)
theorem start32 : Start g32 :=
  wide shape32 (by decide) first32 Seed.seed32 next32 (by decide)

end Sha.Gen
end HarnessX86.Process
