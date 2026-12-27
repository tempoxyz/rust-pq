import HarnessX86.PArrive
import HarnessX86.PSkip
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem launch (h : Real c) (e : Valid z c s.mem) (hj : j<z.total)
    (pc : s.rip=BitVec.ofNat 64 c.hit) (q : Picked c z s j start stop)
    (w : Warm c s v) (hs : start<2^32) :
    ReachesRet image (BitVec.ofNat 64 c.inner) s fun t =>
      MemFrame s.mem t.mem (c.scratch z.sp) ∧ Tracker c z t.mem j ∧
      Fixed c t.mem z.sp (rawBlock s.mem z j) stop ∧
      Active c t z.sp start (rawBlock s.mem z j) (payload (rawBlock s.mem z j)) v := by
  have lo := e.lo
  have d := e.top
  have pj := e.countLt
  have top : z.atBlock j+64≤2^47 := by unfold Batch.atBlock;omega
  have hw : s.mem.accessible z.sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  have le : s.mem.readLE (z.atBlock j+22) 2<65536 := readLE_lt _ _ _
  have en : s.mem.readLE (z.atBlock j+22) 2%65536=(payload (rawBlock s.mem z j)).get 0 2 :=
    Nat.mod_eq_of_lt le
  rcases h with rfl|rfl|rfl
  · refine (launch16 s z j start stop pc q e.al e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj)) (by omega) hs).mono ?_
    rintro t ⟨t4,ti,g,t0,val,m⟩
    obtain ⟨f,tr,pre⟩ := arrived16 s z j start stop q (by omega) (by omega)
    rw [m]
    refine ⟨f,tr,pre,t4,ti,?_,_,t0,by omega,en,val⟩
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := w hn
    exact ⟨(g 14 (by decide)).trans r14,(g 15 (by decide)).trans r15,
      (g 12 (by decide)).trans r12,(g 13 (by decide)).trans r13⟩
  · refine (launch24 s z j start stop pc q e.al e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj)) (by omega) hs).mono ?_
    rintro t ⟨t4,ti,t0,val,m⟩
    obtain ⟨f,tr,pre⟩ := arrived24 s z j start stop q (by omega) (by omega)
    rw [m]
    refine ⟨f,tr,pre,t4,ti,?_,_,t0,by omega,en,val⟩
    exact fun hn => False.elim ((by decide : b24.n≠16) hn)
  · refine (launch32 s z j start stop pc q e.al e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj)) (by omega) hs).mono ?_
    rintro t ⟨t4,ti,t0,val,m⟩
    obtain ⟨f,tr,pre⟩ := arrived32 s z j start stop q (by omega) (by omega)
    rw [m]
    refine ⟨f,tr,pre,t4,ti,?_,_,t0,by omega,en,val⟩
    exact fun hn => False.elim ((by decide : b32.n≠16) hn)

theorem skipped (h : Real c) (e : Valid z c s.mem) (hj : j<z.total)
    (pc : s.rip=BitVec.ofNat 64 c.skip) (q : Picked c z s j start stop)
    (w : Warm c s v) (g : Args c z s.mem) :
    ReachesRet image (BitVec.ofNat 64 c.tail) s fun t =>
      Tail c z t j (rawBlock s.mem z j) (payload (rawBlock s.mem z j))
        ((rawBlock s.mem z j).get 18 4) ∧ Warm c t v ∧ MemFrame s.mem t.mem (c.scratch z.sp) := by
  have lo := e.lo
  have d := e.top
  have top : z.atBlock j+64≤2^47 := by unfold Batch.atBlock;omega
  have hw : s.mem.accessible z.sp c.acc true := accessible_mono _ e.wr (by omega) (by omega)
  rcases h with rfl|rfl|rfl
  · refine (skip16 s z j start stop pc q g e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj))).mono ?_
    rintro t ⟨tt,k,f⟩
    refine ⟨tt,?_,f⟩
    intro hn
    obtain ⟨r14,r15,r12,r13⟩ := w hn
    exact ⟨(k 14 (by decide)).trans r14,(k 15 (by decide)).trans r15,
      (k 12 (by decide)).trans r12,(k 13 (by decide)).trans r13⟩
  · refine (skip24 s z j start stop pc q g e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj))).mono ?_
    rintro t ⟨tt,f⟩
    refine ⟨tt,?_,f⟩
    exact fun hn => False.elim ((by decide : b24.n≠16) hn)
  · refine (skip32 s z j start stop pc q g e.hi hw top (e.ne hj)
      (accessible_read_of_write _ (e.block hj))).mono ?_
    rintro t ⟨tt,f⟩
    refine ⟨tt,?_,f⟩
    exact fun hn => False.elim ((by decide : b32.n≠16) hn)

end Sha.Portable
end HarnessX86.Process
