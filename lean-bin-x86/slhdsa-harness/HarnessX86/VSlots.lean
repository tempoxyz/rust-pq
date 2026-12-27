import HarnessX86.VForm
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

structure Places (v : V) : Prop where
  ad : v.ad+28 ≤ v.save
  gap : v.span+8 = v.ad
  hp : v.hp+8 ≤ v.span
  mask : v.mask+8 ≤ v.span
  layers : v.dl+8 ≤ v.span
  key : v.root+v.n ≤ v.span

theorem places16 : Places v16 := by constructor <;> decide
theorem places24 : Places v24 := by constructor <;> decide
theorem places32 : Places v32 := by constructor <;> decide

def draft (v : V) (sp : Nat) := [(sp-40,sp),(sp+v.span,sp+v.ad+28)]

theorem packValid (m : Memory) (v : V) (g : Layout v) (r : Places v)
    (lo : 40 ≤ sp) (hi : sp+v.frame ≤ 2^47) (ht : T < 2^64) (hl : L < 2^32)
    (q : n < 50000) (md : Nat) (hm : md ≤ 64) :
    let u := forestArgs v m sp n md T L
    MemFrame m u (draft v sp) ∧ u.readLE (sp-40) 8 = v.ft ∧
      u.readLE (sp-32) 8 = md ∧ u.readLE (sp-24) 8 = seed ∧ u.readLE (sp-16) 8 = sp+v.ad ∧
      u.readLE (sp+v.span) 8 = n ∧
      u.readLE (sp+v.ad) 8 = T ∧ u.readLE (sp+v.ad+8) 4 = 0 ∧
      u.readLE (sp+v.ad+12) 4 = 3 ∧ u.readLE (sp+v.ad+16) 4 = L := by
  have := r.ad
  have := r.gap
  have := g.after.2.1
  have fr : v.frame = v.save+56 := rfl
  have : seed < 2^47 := by decide
  simp only [forestArgs,descriptor]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp [draft] <;> intros <;> omega)
    exact MemFrame.refl _ _
  all_goals
    repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
                 | rw [Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega)]
    all_goals first | omega | rfl | rw [Nat.sub_self] | rw [show sp+v.ad+12-(sp+v.ad+8)=4 by omega]

theorem fromDraft (g : Places v) (f : MemFrame m m1 (draft v sp)) :
    MemFrame m m1 (internal v sp) := by
  have := g.ad
  exact f.mono (by simp [draft,internal];intros;omega)

theorem rootEq (v : V) (sp : Nat) (f : MemFrame m m1 rs) (h : Outside (sp+v.root) v.n rs) :
    root v m1 sp = root v m sp := by unfold root;rw [bytes_frame f _ _ h]

structure Prepared (v : V) (p : Spec.Params) (s : State) (sp ptr T L : Nat) : Prop where
  pc : s.rip = BitVec.ofNat 64 v.form
  stack : s.regs 4 = BitVec.ofNat 64 sp
  values : ready v s p.xmssSigBytes p.forsSigBytes T L
  height : s.regs v.ar = BitVec.ofNat 64 p.a
  bytes : mdSize v s sp p.mdBytes
  point : s.mem.readLE (sp+v.dp) 8 = ptr
  data : ParamsOnStack v s sp p.hp p.k p.d p.sigBytes
  mask : s.mem.readLE (sp+v.mask) 8 = 2^p.hp-1
  shift : s.mem.readLE (sp+v.shift) 8 = p.hp

theorem Prepared.after (d : Prepared v p s sp ptr T L) (g : Places v)
    (f : MemFrame s.mem m (draft v sp)) (hh : m.readLE (sp+v.span) 8 = v.total p) :
    Static v sp p m := by
  have := g.hp
  have := g.mask
  have := g.layers
  exact ⟨(f.readLE _ _ (by simp [draft];omega)).trans d.data.height,
    (f.readLE _ _ (by simp [draft];omega)).trans d.data.levels,
    (f.readLE _ _ (by simp [draft];omega)).trans d.mask,
    (f.readLE _ _ (by simp [draft,V.shift];omega)).trans d.shift,hh⟩

end Verify
end HarnessX86.Process
