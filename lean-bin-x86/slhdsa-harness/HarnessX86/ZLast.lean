import HarnessX86.ZRead
import HarnessX86.ZSeal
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

def emit (v : Z) (sp : Nat) := [(sp+v.stage,sp+v.stage+v.n),(sp+v.s.r,sp+v.s.r+v.n)]

theorem extract (take : Take v) (send : Deliver v) (e : SignF.Space v.s sp s.mem)
    (pc : s.rip=BitVec.ofNat 64 v.perm) (r4 : s.regs 4=BitVec.ofNat 64 sp) :
    ReachesRet image (BitVec.ofNat 64 v.preHash) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 14=s.regs 14 ∧
      MemFrame s.mem t.mem (emit v sp) ∧ outBytes t.mem (sp+v.s.r) v.n=outBytes s.mem (sp+v.aa) v.n := by
  refine chain (take s sp pc r4 e.hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t3,t5,t14,mt⟩
  refine (send t sp tp (t4.trans r4) e.al e.hi (by rw [mt];exact e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,u3,u5,u14,mu⟩
  refine ⟨u4.trans (t4.trans r4),u3.trans t3,u5.trans t5,u14.trans t14,?_⟩
  rw [mu,savedR,mt]
  by_cases n : v.n=16
  · rw [ite_eq_left n]
    have eq : v.stage=v.s.r := by simp [Z.stage,n]
    rw [eq]
    exact ⟨(copy_frame ..).mono (fun _ _ h => h.2),copy_out ..⟩
  · rw [ite_eq_right n]
    exact ⟨(copy_frame ..).trans (copy_frame ..) (by simp [emit]),
      (copy_out ..).trans (copy_out ..)⟩

structure Back (v : Z) : Prop extends Final v where
  take : Take v
  send : Deliver v
  cap : v.n=24 → v.aa+208≤v.s.out
  skOut : v.s.sk+v.n≤v.s.out ∨ v.s.out+8≤v.s.sk
  reg32 : v.n=32 → v.outreg=5

theorem back16 : Back z16 := ⟨final16,take16,deliver16,by decide,by decide,by decide⟩
theorem back24 : Back z24 := ⟨final24,take24,deliver24,by decide,by decide,by decide⟩
theorem back32 : Back z32 := ⟨final32,take32,deliver32,by decide,by decide,by decide⟩

def lower (v : Z) (sp : Nat) := (sp+v.s.out,sp+v.s.out+8)::area v sp

def Destination (v : Z) (sp out : Nat) (s : State) : Prop :=
  (v.n=32 → s.regs 5=BitVec.ofNat 64 out) ∧ (v.n≠32 → s.mem.readLE (sp+v.s.out) 8=out)

theorem Back.run (b : Back v) (e : SignF.Space v.s sp s.mem)
    (pc : s.rip=BitVec.ofNat 64 v.clone) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (oh : prior v s out) (ob : out<2^47) (o24 : v.n=24 → s.mem.readLE (sp+v.s.out) 8=out)
    (lt : s.mem.readLE (sp+v.acc+200) 8<136) :
    ReachesRet image (BitVec.ofNat 64 v.preHash) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 3=s.regs 3 ∧ t.regs 14=s.regs 14 ∧
      MemFrame s.mem t.mem (lower v sp) ∧ Destination v sp out t ∧
      outBytes t.mem (sp+v.s.r) v.n =
        Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (sp+v.acc))) 0 v.n := by
  have := e.lo
  have := b.layout.sizes
  have := b.layout.opt
  have : 0x230000≤bssEnd := by decide
  refine bind (b.toFinal.run e pc h4 oh ob lt) ?_
  rintro t tp rt ⟨t4,t3,t5,t14,ft,o,sq⟩
  have et := e.pass ft rt (by simp [finalArea];omega)
  refine (extract b.take b.send et tp t4).mono ?_
  rintro u ⟨u4,u3,u5,u14,fu,eu⟩
  obtain ⟨_,_,_,_,away⟩ := b.gaps.stable sp
  refine ⟨u4,u3.trans t3,u14.trans t14,?_,⟨?_,?_⟩,?_⟩
  · refine ft.trans fu ?_
    intro a n h
    simp [lower,area] at h
    by_cases k : v.n=16 <;> simp [finalArea,emit,Z.slot,Z.width,k,Z.stage] at h ⊢ <;> omega
  · intro n
    have p := oh (by omega)
    rw [u5,t5]
    have eq : v.outreg=5 := b.reg32 n
    rw [eq] at p;exact p
  · intro n
    have keep := fu.readLE (sp+v.s.out) 8 (by simp [emit];simp [area] at away;omega)
    rw [keep]
    by_cases small : v.n=16
    · exact o small
    have m24 : v.n=24 := by omega
    have := b.cap m24
    have := b.addr
    exact (ft.readLE _ _ (by simp [finalArea];omega)).trans (o24 m24)
  · rw [eu,← sq,squeeze_get _ _ _ _ (by omega),Nat.add_zero]

end PrfMsg
end HarnessX86.Process
