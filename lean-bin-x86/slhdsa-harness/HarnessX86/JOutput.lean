import HarnessX86.JCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def moveHeader (m : Memory) (a d len : Nat) :=
  (m.writeLE (d+16) 8 len).writeLE d 16 (m.readLE a 16)

def Publish (v : J) : Prop :=
  ∀ (s : State) (z : Args) (len cap : Nat), s.rip=BitVec.ofNat 64 v.copyH →
    s.regs 4=BitVec.ofNat 64 z.sp → ready v z true s len cap → fields v z s.mem →
    z.sp+v.frame≤z.out → z.out+24≤2^47 → len+z.hl≤50000 →
    s.mem.accessible z.sp v.save true → s.mem.accessible z.out 24 true →
    ReachesRet image (BitVec.ofNat 64 v.finish) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧
      t.mem=moveHeader (s.mem.writeLE (z.sp+v.vec+16) 8 (len+z.hl)) (z.sp+v.vec) z.out (len+z.hl)

macro "js_out " v:term " to " dst:num : tactic => `(tactic| (
  rintro s z len cap pc h4 ⟨⟨rf,rp,rh,rt,ro⟩,lr,_⟩ ⟨mf,mp,mh,mt,mo⟩ lo hi lim wr out
  simp [J.after,$v:term,J.frame,slot,reg] at rf rp rh rt ro mf mp mh mt mo lr lo wr
  have eq : BitVec.ofNat 64 len + BitVec.ofNat 64 z.hl=BitVec.ofNat 64 (len+z.hl) := by bv_omega
  janus64_run [eq] until [$dst]
  all_goals simp [moveHeader,eq,rh,lr,Nat.add_assoc,
    Nat.mod_eq_of_lt (show len+z.hl<18446744073709551616 by omega)]
  all_goals rw [readLE_writeLE_disjoint _ _ (by omega)]))

theorem publish_k16 : Publish k16 := by js_out k16 to 0x219829
theorem publish_k24 : Publish k24 := by js_out k24 to 0x21d2e6
theorem publish_k32 : Publish k32 := by js_out k32 to 0x220bf7
theorem publish_s16 : Publish s16 := by js_out s16 to 0x2063f4
theorem publish_s24 : Publish s24 := by js_out s24 to 0x20c9f8
theorem publish_s32 : Publish s32 := by js_out s32 to 0x213fba
end Serialize
end HarnessX86.Process
