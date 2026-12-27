import HarnessX86.UThash
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Plus
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys Thash
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def secretArgs (z : Args) : Args := {z with dst:=z.sp+40}
def hashArgs (z : Args) : Args := {z with sk:=z.sp+40, addr:=z.sp+8}
def pushed := [3,12,14,15]
def reserved (s : State) (sp : Nat) := (spill s (sp+4328) pushed).writeLE (sp+232) 8 0

def savedArgs (z : Args) (s t : State) :=
  t.regs 3=BitVec.ofNat 64 z.ctx ∧ t.regs 12=BitVec.ofNat 64 z.addr ∧
  t.regs 14=BitVec.ofNat 64 (z.sp+40) ∧ t.regs 15=BitVec.ofNat 64 z.dst ∧
  t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13

theorem savedArgs.pass (r : savedArgs z s t) (h : saved t u) : savedArgs z s u :=
  ⟨h.r3.trans r.1,h.r12.trans r.2.1,h.r14.trans r.2.2.1,h.r15.trans r.2.2.2.1,
    h.r5.trans r.2.2.2.2.1,h.r13.trans r.2.2.2.2.2⟩

def Enter (w : Format) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 w.q.wots →
    s.regs 4=BitVec.ofNat 64 (z.sp+4360) → Keys.argRegs z s →
    8≤z.sp → z.sp+4368≤2^47 → s.mem.accessible (z.sp-8) 4376 true →
    ReachesRet image (BitVec.ofNat 64 w.q.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ Keys.argRegs (secretArgs z) t ∧ savedArgs z s t ∧
      t.mem=(reserved s z.sp).writeLE (z.sp-8) 8 (w.q.wots+51)

def Again (w : Format) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 (w.q.wots+51) →
    s.regs 4=BitVec.ofNat 64 sp → 8≤sp → sp+8≤2^47 →
    s.mem.accessible (sp-8) 16 true →
    ReachesRet image (BitVec.ofNat 64 w.q.code.entry) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=s.regs 3+BitVec.ofNat 64 (Seed.smallAt w.q.n) ∧
      t.regs 6=s.regs 14 ∧ t.regs 2=BitVec.ofNat 64 w.q.l ∧ t.regs 1=0x200388#64 ∧
      t.regs 8=67#64 ∧ t.regs 9=0x200494#64 ∧
      t.mem=(s.mem.writeLE sp 8 67).writeLE (sp-8) 8 (w.q.wots+93) ∧ saved s t

macro "wpk_enter " u:term " keys " q:term " toPC " k:term : tactic => `(tactic| (
  intro s z pc h4 r lo hi hw
  obtain ⟨h7,h6,h2,h1⟩ := r
  simp [$u:term,$q:term] at pc ⊢
  janus64_run until [$k:term]
  simp [Keys.argRegs,secretArgs,savedArgs,setRegF,h7,h6,h2,h1]
  all_goals repeat' first | constructor | bv_omega | rfl))

macro "wpk_again " u:term " keys " q:term " variant " c:term " toPC " k:term : tactic => `(tactic| (
  intro s sp pc h4 lo hi hw
  simp [$u:term,$q:term,$c:term,Variant.l,Variant.n,Seed.smallAt] at pc ⊢
  janus64_run until [$k:term]
  simp [saved,setRegF]
  all_goals repeat' first | constructor | bv_omega | rfl))

theorem enter16 : Enter u16 := by wpk_enter u16 keys q16 toPC 0x209a50
theorem again16 : Again u16 := by wpk_again u16 keys q16 variant Portable.b16 toPC 0x20a480

theorem enter24 : Enter u24 := by wpk_enter u24 keys q24 toPC 0x20fdf0
theorem again24 : Again u24 := by wpk_again u24 keys q24 variant Portable.b24 toPC 0x210890

theorem enter32 : Enter u32 := by wpk_enter u32 keys q32 toPC 0x2164d0
theorem again32 : Again u32 := by wpk_again u32 keys q32 variant Portable.b32 toPC 0x216ff0

end Sha.Plus
end HarnessX86.Process
