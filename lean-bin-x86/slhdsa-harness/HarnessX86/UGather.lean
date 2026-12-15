import HarnessX86.URead16
import HarnessX86.URead24
import HarnessX86.URead32
import HarnessX86.UPad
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

def Gather (w : Format) :=
  ∀ (s t : State) (z : Args), t.rip=BitVec.ofNat 64 w.start →
    t.regs 4=BitVec.ofNat 64 z.sp → Home w z s t → Reading w z t →
    z.sp+w.localSz≤2^47 → z.sk+4288≤2^47 →
    (z.sp+w.localSz≤z.sk ∨ z.sk+4288≤z.sp) → t.mem.accessible z.sp w.localSz true →
    t.mem.accessible z.sk 4288 false →
    ReachesRet image (BitVec.ofNat 64 w.stop) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ Home w z s u ∧
      (w.q.n=16 → u.regs 1=0#64) ∧
      MemFrame t.mem u.mem [(z.sp+w.r,z.sp+w.r+w.data)] ∧
      outBytes u.mem (z.sp+w.r) w.data=get w z t.mem

theorem gather16 : Gather u16 := by
  intro s t z pc h4 hold r hs ha ne hw hr
  have raw : t.regs 12=BitVec.ofNat 64 z.sk ∧ t.regs 1=0#64 := r
  refine (read16 t z.sp z.sk pc h4 raw.1 hs ha ne hw hr).mono ?_
  rintro u ⟨g,f,o⟩
  refine ⟨by rw [g,h4],?_,by rw [g];exact fun _ => raw.2,f,o⟩
  unfold Home;rw [g];exact hold

theorem read24 : Gather u24 := by
  intro s t z pc h4 hold r hs ha ne hw hr
  simp [Reading,Home,u24,q24,Variant.n,Portable.b24] at r hold
  refine (gather24 z.sp z.sk 17 (i:=0) (by decide) rfl pc h4 r.1 r.2 hs ha ne hw hr).mono ?_
  rintro u ⟨c,x13,f,o⟩
  refine ⟨c.1.trans h4,?_,by intro h; contradiction,?_,o⟩
  · simp [Home,u24,q24,Variant.n,Portable.b24,c.2.1,c.2.2.1,c.2.2.2,x13,hold]
  · change MemFrame t.mem u.mem [(z.sp+158,z.sp+158+1224)]
    simpa [Nat.add_assoc] using f

theorem read32 : Gather u32 := by
  intro s t z pc h4 hold r hs ha ne hw hr
  simp [Reading,Home,u32,q32,Variant.n,Portable.b32] at r hold
  refine (gather32 z.sp z.sk 33 (i:=0) rfl pc h4 r.1 r.2 hs ha ne hw hr).mono ?_
  rintro u ⟨c,f,o⟩
  refine ⟨c.1.trans h4,?_,by intro h; contradiction,?_,o⟩
  · simp [Home,u32,q32,Variant.n,Portable.b32,c.2.1,c.2.2.1,c.2.2.2,hold]
  · change MemFrame t.mem u.mem [(z.sp+150,z.sp+150+2144)]
    simpa [Nat.add_assoc] using f

theorem packers (h : Real w) : Gather w ∧ Pad w := by
  rcases h with rfl|rfl|rfl
  · exact ⟨gather16,pad16⟩
  · exact ⟨read24,pad24⟩
  · exact ⟨read32,pad32⟩

end Sha.Thash
end HarnessX86.Process
