import HarnessX86.ZEnter
import HarnessX86.ZStream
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

def area (v : Z) (sp : Nat) :=
  [(sp-248,sp),(sp+v.stage,sp+v.stage+v.n),(sp+v.aa,sp+v.aa+208),
    (sp+v.acc,sp+v.acc+208),(sp+v.s.r,sp+v.s.r+v.n)]
def before (v : Z) (sp : Nat) :=
  [(sp+v.s.sk,sp+v.s.sk+v.n),(sp+v.key,sp+v.key+v.n),(sp+v.acc,sp+v.acc+208)]

structure Gaps (v : Z) : Prop where
  reg : v.n≠24 → v.outreg=5 ∨ v.outreg=13
  sk : v.s.sk+v.n≤v.key
  par : v.s.par+8≤v.s.out
  stable : ∀ sp, Outside (sp+v.s.par) 8 (before v sp) ∧
    (v.n=24 → Outside (sp+v.s.out) 8 (before v sp)) ∧
    Outside (sp+v.s.par) 8 (area v sp) ∧ Outside (sp+v.s.sk) v.n (area v sp) ∧
    Outside (sp+v.s.out) 8 (area v sp)
  ret : v.perm<0x21a3c0 ∨ 0x21a3c0+1382≤v.perm

macro "z_gaps" : tactic => `(tactic| (
  refine ⟨by decide,by decide,by decide,?_,by decide⟩
  intro sp; simp [area,before,Z.stage,Z.s,SignHT.H.s,SignHT.H.c,SignF.S.frame] <;> omega))

theorem gaps16 : Gaps z16 := by z_gaps
theorem gaps24 : Gaps z24 := by z_gaps
theorem gaps32 : Gaps z32 := by z_gaps

theorem prior.pass (h : prior v s out) (g : Gaps v) (k : Keep s t) : prior v t out := by
  intro n
  refine Eq.trans ?_ (h n)
  rcases g.reg n with a|a
  · rw [a,k.2.2.1]
  · rw [a,k.2.2.2.1]

def openArea (v : Z) (sp : Nat) := [(sp-4096,sp+v.s.save+48)]

structure Fresh (v : Z) (s t : State) (sp out par : Nat) : Prop where
  frame : MemFrame s.mem t.mem (openArea v sp)
  saves : slots s t.mem (sp+v.s.save) Serialize.pushes
  words : t.mem.readLE (sp+v.s.par) 8=par
  output : v.n=24 → t.mem.readLE (sp+v.s.out) 8=out
  key : outBytes t.mem (sp+v.s.sk) v.n=outBytes s.mem Verify.seed v.n
  prf : outBytes t.mem (sp+v.key) v.n=outBytes s.mem (Verify.seed+v.n) v.n
  state : sponge t.mem (sp+v.acc)=Spec.Keccak.initial
  pos : t.mem.readLE (sp+v.acc+200) 8=0

theorem fresh (l : Layout v) (g : Gaps v) (lo : bssEnd+4096≤sp)
    (hp : par<2^47) (ho : out<2^47) (m : t.mem=zeroBlocks (loaded v s sp out par) (sp+v.acc) 13) :
    Fresh v s t sp out par := by
  have := l.input
  have := l.stack
  have := l.key
  have := g.sk
  have := g.par
  obtain ⟨pa,oa,_⟩ := g.stable sp
  let u := startMem v s sp out par
  let w := copyMem u (sp+v.s.sk) Verify.seed v.n
  have f : MemFrame (spill s (sp+v.s.save) Serialize.pushes) u [(sp,sp+v.s.save)] := by
    unfold u startMem;split
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
      exact MemFrame.refl _ _
    · exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have f0 := (spill_frame s (sp+v.s.save) Serialize.pushes).trans f (rs'' := openArea v sp)
    (by simp [Serialize.pushes,openArea] <;> intros <;> omega)
  have fw : MemFrame u w [(sp+v.s.sk,sp+v.s.sk+v.n)] := copy_frame ..
  have fl : MemFrame w (loaded v s sp out par) [(sp+v.key,sp+v.key+v.n)] := copy_frame ..
  rw [zeroBlocks_ok] at m
  have ft : MemFrame (loaded v s sp out par) t.mem [(sp+v.acc,sp+v.acc+208)] := by
    rw [m];exact memFrame_writeLE' ..
  have p := fl.trans ft (rs'' := [(sp+v.key,sp+v.key+v.n),(sp+v.acc,sp+v.acc+208)])
    (by simp <;> intros <;> omega)
  have b := fw.trans p (rs'' := before v sp) (by simp [before] <;> intros <;> omega)
  have end0 := f.trans b (rs'' := [(sp,sp+v.s.save)]) (by simp [before] <;> intros <;> omega)
  refine ⟨f0.trans b (by simp [before,openArea] <;> intros <;> omega),
    (spill_ok _ _ _).frame end0 (by simp [Serialize.pushes]),?_,?_,?_,?_,by rw [m];exact init_sponge ..,?_⟩
  · rw [b.readLE _ _ pa];unfold u startMem
    split <;> try rw [readLE_writeLE_disjoint _ _ (by omega)]
    all_goals rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · intro n;rw [b.readLE _ _ (oa n)];unfold u startMem
    rw [ite_eq_left n,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · have := (g.stable sp).2.2.2.1
    simp [area] at this
    rw [bytes_frame p _ _ (by simp;omega)]
    exact (copy_out ..).trans (bytes_frame f0 _ _ (by simp [openArea];omega))
  · rw [bytes_frame ft _ _ (by simp;omega)]
    exact (copy_out w _ _ _).trans ((bytes_frame fw _ _ (by simp;omega)).trans
      (bytes_frame f0 _ _ (by simp [openArea];omega)))
  · rw [m,Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.zero_div,Nat.zero_mod]

end PrfMsg
end HarnessX86.Process
