import HarnessX86.VCall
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

theorem Route.step (c : Route v) (pr : Profile v p) (e : Area v sp s.mem)
    (r : Static v sp p s.mem) (pool : Pool s.mem off) (budget : off+3072 ≤ limit)
    (pc : s.rip = BitVec.ofNat 64 v.loop) (w : live v s sp (v.ht p) p.xmssSigBytes i x T L)
    (hi : i < p.d) (ht : T < 2^64) (hl : L < 2^32) (le : x+p.xmssSigBytes ≤ v.total p) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=p.d then v.test else v.loop)) s fun t =>
      live v t sp (v.ht p) p.xmssSigBytes (i+1) (x+p.xmssSigBytes) (T >>> p.hp) (T%2^p.hp) ∧
      MemFrame s.mem t.mem (paths v sp) ∧ (∃ last, off ≤ last ∧ last ≤ off+3072 ∧ Pool t.mem last) ∧
      outBytes t.mem (sp+v.node) v.n = v.parent p s.mem sp x i T L := by
  have lo := e.lo
  obtain ⟨_,_,a,b,_⟩ := bot
  refine chain (c.call pr e r pool budget pc w hi ht hl le) ?_
  rintro t tp ⟨t4,k,ft,⟨last,lb,ub,pt⟩,out⟩
  refine chain (c.move t sp tp t4 (by omega) e.al e.hi
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega)))) ?_
  rintro u up ⟨ku,u4,mu⟩
  have fu : MemFrame t.mem u.mem [(sp+v.node,sp+v.node+v.n)] := by rw [mu];exact copy_frame ..
  have ff := ft.trans fu (rs'' := paths v sp) (by simp [paths];intros;omega)
  have ru := r.pass c.sep lo ff
  refine (c.advance u sp (v.ht p) p.xmssSigBytes i (x+p.xmssSigBytes) T p.hp p.d up u4
    (c.preserve k ku) hi pr.valid.d_le ht pr.valid.hp_pos pr.valid.hp_le e.hi
    ((ff.accessible _ _ _).trans (e.wr (by omega) (by omega))) ru.mask ru.shift ru.d).mono ?_
  rintro y ⟨wy,my⟩
  rw [my]
  exact ⟨wy,ff,⟨last,lb,ub,pt.pass fu (by simp;omega) (by simp;omega)⟩,by rw [mu,copy_out];exact out⟩

end Verify
end HarnessX86.Process
