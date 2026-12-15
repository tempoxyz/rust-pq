import HarnessX86.QAfter
import HarnessX86.QFold
import HarnessX86.QClear16
import HarnessX86.QClear24
import HarnessX86.QClear32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

theorem entry (h : Known q) : Enter q ∧ Clears q.zero q.after ∧ Flip q := by
  rcases h with rfl|rfl|rfl
  · exact ⟨enter16,clear16,flip16⟩
  · exact ⟨enter24,clear24,flip24⟩
  · exact ⟨enter32,clear32,flip32⟩

theorem before.stays (r : before z s t ad) (g : u.regs=t.regs) (v : u.xmm=t.xmm) :
    before z s u ad := by
  unfold before retained at *
  rw [g,v];exact r

theorem prepareBlocks (h : Known q) (e : SkRoom q z s.mem) (pc : s.rip=BitVec.ofNat 64 q.entry)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+4328)) (r : argRegs z s) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      retained z s t ∧ MemFrame s.mem t.mem [(z.sp,z.sp+4328)] ∧
      slots s t.mem (z.sp+4304) pushSet ∧
      ∀j,j<q.l → outBytes t.mem (atCell z j) 64=
        Digest.cell (prfAddr (adrs s.mem z.addr) j) q.n (outBytes s.mem z.sk q.n) := by
  have lo := e.lo
  have sa := e.addr
  have ss := e.sk
  have hl := h.shape.cap
  obtain ⟨start,zero,flip⟩ := entry h
  refine chain (start s z pc h4 r e.hi e.addrHi (by omega) (e.wr (by omega) (by omega)) e.addrR) ?_
  rintro t tp ⟨b,m⟩
  have f : MemFrame (spill s (z.sp+4304) pushSet) t.mem [(z.sp,z.sp+4304)] := by
    rw [m]; exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have hi := e.hi
  have tw : t.mem.accessible z.sp 4304 true :=
    (f.accessible _ _ _).trans (((spill_frame _ _ _).accessible _ _ _).trans (e.wr (by omega) (by omega)))
  refine chain (zero t z.sp tp b.1.2.2.1 e.align (by omega) tw) ?_
  rintro u up ⟨r',v,fu⟩
  refine chain (flip s u z _ up (b.stays r' v) (readLE_lt _ _ _) (readLE_lt _ _ _) e.align (by omega)
    ((fu.accessible _ _ _).trans tw)) ?_
  rintro a ap ⟨ra,prep,ma⟩
  have ga : MemFrame (spill s (z.sp+4304) pushSet) a.mem [(z.sp,z.sp+4304)] := by
    rw [ma];exact memFrame_write_in (f.trans fu (by simp;intros;omega)) _ _ _ (by simp;intros;omega)
  have fa : MemFrame s.mem a.mem [(z.sp,z.sp+4328)] :=
    (spill_frame _ _ _).trans ga (by simp [pushSet];intros;omega)
  refine (populate h q.l h.shape.pos (Nat.zero_add _) (e.pass fa (by simp;omega)) ap prep).mono ?_
  rintro w ⟨k,fw,pop⟩
  have fg : MemFrame (spill s (z.sp+4304) pushSet) w.mem [(z.sp,z.sp+4304)] :=
    ga.trans fw (by simp [atCell];intros;omega)
  refine ⟨ra.next k,fa.trans fw (by simp [atCell];intros;omega),
    (spill_ok _ _ _).frame fg (by simp),?_⟩
  intro j hj
  rw [pop j (Nat.zero_le _) hj,bytes_frame fa _ _ (by simp;omega)]

end Sha.Keys
end HarnessX86.Process
