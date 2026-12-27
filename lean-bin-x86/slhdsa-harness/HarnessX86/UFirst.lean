import HarnessX86.UPath
import HarnessX86.URelay24
import HarnessX86.URelay32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}
open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run)
variable {v : List Word} {o target : Nat}

def Launch (o pc ret : Nat) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 pc → s.regs 4=BitVec.ofNat 64 sp →
    8≤sp → sp+(o+64)≤2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x211600#64 s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp-8) ∧ t.regs 7=BitVec.ofNat 64 (sp+o) ∧
      t.regs 6=s.regs 12 ∧ t.regs 2=BitVec.ofNat 64 (sp+(o+64)) ∧
      t.regs 1=2304#64 ∧ t.regs 8=0#64 ∧ t.regs 14=BitVec.ofNat 64 (sp+(o+64)) ∧
      t.regs 15=BitVec.ofNat 64 (sp+o) ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧
      t.regs 13=s.regs 13 ∧ t.mem=s.mem.writeLE (sp-8) 8 ret

macro "thash_launch" : tactic => `(tactic| (
  intro s sp pc h4 lo hi hw
  janus64_run until [0x211600]
  all_goals repeat' first | constructor | bv_omega))

theorem launch24 : Launch 72 0x211336 0x211359 := by thash_launch

theorem path24 : Path 72 0x2115c3 10 0x211359 1 := by
  refine .next relay24_1 (by decide) (by decide) ?_
  refine .next relay24_2 (by decide) (by decide) ?_
  refine .next relay24_3 (by decide) (by decide) ?_
  refine .next relay24_4 (by decide) (by decide) ?_
  refine .next relay24_5 (by decide) (by decide) ?_
  refine .next relay24_6 (by decide) (by decide) ?_
  refine .next relay24_7 (by decide) (by decide) ?_
  refine .next relay24_8 (by decide) (by decide) ?_
  refine .next relay24_9 (by decide) (by decide) ?_
  exact .stop last24

theorem launch32 : Launch 64 0x217b5c 0x217b7f := by thash_launch

theorem path32 : Path 64 0x217fe9 18 0x217b7f 1 := by
  refine .next relay32_1 (by decide) (by decide) ?_
  refine .next relay32_2 (by decide) (by decide) ?_
  refine .next relay32_3 (by decide) (by decide) ?_
  refine .next relay32_4 (by decide) (by decide) ?_
  refine .next relay32_5 (by decide) (by decide) ?_
  refine .next relay32_6 (by decide) (by decide) ?_
  refine .next relay32_7 (by decide) (by decide) ?_
  refine .next relay32_8 (by decide) (by decide) ?_
  refine .next relay32_9 (by decide) (by decide) ?_
  refine .next relay32_10 (by decide) (by decide) ?_
  refine .next relay32_11 (by decide) (by decide) ?_
  refine .next relay32_12 (by decide) (by decide) ?_
  refine .next relay32_13 (by decide) (by decide) ?_
  refine .next relay32_14 (by decide) (by decide) ?_
  refine .next relay32_15 (by decide) (by decide) ?_
  refine .next relay32_16 (by decide) (by decide) ?_
  refine .next relay32_17 (by decide) (by decide) ?_
  exact .stop last32

theorem runBig {nb pc dst key : Nat} (l : Launch o pc ret) (hret : ret<2^47)
    (p : Path o dst nb ret 1) (e : Big s.mem sp o) (sz : nb≤18) (pos : 0<nb)
    (entry : s.rip=BitVec.ofNat 64 pc) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h12 : s.regs 12=BitVec.ofNat 64 key) (hiK : key+64≤2^47)
    (ne : sp≤key ∨ key+64≤sp-1400) (hr : s.mem.accessible key 64 false)
    (b : Bank s.mem key v) (hv : v.length=8)
    (data : outBytes s.mem (sp+(o+64)) (128*nb)=msg) :
    ReachesRet image (BitVec.ofNat 64 dst) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 13=s.regs 13 ∧
      MemFrame s.mem t.mem (wide sp o) ∧ Bank t.mem sp (run v msg nb) := by
  have lo := e.lo
  have hi := e.hi
  refine chain (l s sp entry h4 (by omega) (by omega) (e.access (by omega) (by omega))) ?_
  rintro t tp ⟨t4,t7,t6,t2,t1,t8,t14,t15,t3,t5,t13,mt⟩
  refine chain (call64 s t sp (sp+o) key (sp+(o+64)) 0 2304 ret tp t4 t7 (t6.trans h12)
    t2 t1 t8 mt lo (by omega) hret (by omega) hiK hi (by omega) (by omega) ne (by omega)
    (e.access (by omega) (by omega)) (e.access (by omega) (by omega)) hr
    (accessible_read_of_write _ (e.access (by omega) (by omega))) e.rom b hv) ?_
  rintro u up ⟨u4,g,f,bu⟩
  have eu := e.pass f (by simp;omega)
  have bd : Bank u.mem (sp+o) (run v msg 1) := by
    have be := block_eq data (i:=0) (by omega)
    rw [Digest.D64.succ,Digest.D64.nilRun,← be]
    exact bu
  refine (p.apply eu sz hv (by decide) up u4 (by simp) (g.r14.trans t14)
    (g.r15.trans t15) bd ((bytes_frame f _ _ (by simp;omega)).trans data)).mono ?_
  rintro y ⟨y4,c,fy,by'⟩
  refine ⟨y4,c.1.trans (g.r3.trans t3),c.2.1.trans (g.r5.trans t5),
    c.2.2.1.trans (g.r13.trans t13),f.trans fy ?_,by'⟩
  simp [wide];intros;omega

end Sha.Thash
end HarnessX86.Process
