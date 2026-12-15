import HarnessX86.URelay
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

/-- A chain of unrolled SHA-512 calls, each moving an entire intermediate
state through four xmm registers. Its indices are block numbers. -/
inductive Path (o dst blocks : Nat) : Nat → Nat → Prop
  | stop {pc : Nat} (endCode : LastRoll o pc dst) : Path o dst blocks pc blocks
  | next {pc ret i : Nat} (body : Relay o pc ret i) (lo : ret<2^47)
      (lt : i<blocks) (tail : Path o dst blocks ret (i+1)) : Path o dst blocks pc i

def wide (sp o : Nat) := [(sp-1400,sp+(o+64))]

structure Big (m : Memory) (sp o : Nat) : Prop where
  cap : 64≤o
  al : sp%16=0
  lo : 0x227db0≤sp-1400
  hi : sp+(o+64)+2304≤2^47
  wr : m.accessible (sp-1400) (1400+o+64+2304) true
  rom : Constants m

theorem Big.pass (e : Big m sp o) (f : MemFrame m m1 rs)
    (off : Outside 0x200000 0x27db0 rs) : Big m1 sp o :=
  ⟨e.cap,e.al,e.lo,e.hi,(f.accessible _ _ _).trans e.wr,e.rom.pass f off⟩

theorem Big.access (e : Big m sp o) {p k : Nat}
    (l : sp-1400≤p) (h : p+k≤sp+(o+64)+2304) : m.accessible p k true := by
  have := e.lo
  exact accessible_mono _ e.wr l (by omega)

theorem block_eq (b : outBytes m a len=msg) (h : 128*i+128≤len) :
    outBytes m (a+128*i) 128=blockAt msg i := by
  rw [out_take _ _ _ (len-128*i) (by omega),out_drop _ _ _ _ (by omega),b]; rfl

theorem Path.apply {pc dst nb : Nat} (path : Path o dst nb pc i)
    (e : Big s.mem sp o) (top : nb≤18) (hv : v.length=8) (pos : 0<i)
    (p : s.rip=BitVec.ofNat 64 pc) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h12 : i≠1 → s.regs 12=BitVec.ofNat 64 sp)
    (h14 : s.regs 14=BitVec.ofNat 64 (sp+(o+64))) (h15 : s.regs 15=BitVec.ofNat 64 (sp+o))
    (b : Bank s.mem (sp+o) (run v msg i)) (data : outBytes s.mem (sp+(o+64)) (128*nb)=msg) :
    ReachesRet image (BitVec.ofNat 64 dst) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ Carry s t ∧ MemFrame s.mem t.mem (wide sp o) ∧
      Bank t.mem sp (run v msg nb) := by
  have lo := e.lo
  have hi := e.hi
  have oc := e.cap
  induction path generalizing s with
  | stop lastCode =>
    refine (lastCode s sp p h4 e.al (by omega) (e.access (by omega) (by omega))).mono ?_
    rintro t ⟨g,mt⟩
    obtain ⟨f,c⟩ := roll_ok s.mem sp o
    rw [mt]
    refine ⟨by rw [g,h4],by simp [Carry,g],f.mono (by simp [wide];intros;omega),
      b.move c (by rw [Digest.D64.run_len _ _ _ hv];decide)⟩
  | @next pc ret i body lr lt tail ih =>
    refine chain (body s sp p h4 h12 e.al (by omega) (by omega)
      (e.access (by omega) (by omega))) ?_
    rintro t tp ⟨t4,t7,t6,t2,t1,t8,t12,c,mt⟩
    let x := {s with mem:=roll s.mem sp o}
    have f : MemFrame s.mem x.mem [(sp,sp+64)] := (roll_ok _ _ _).1
    have ex := e.pass f (by simp;omega)
    have len := Digest.D64.run_len _ msg i hv
    have bank : Bank x.mem sp (run v msg i) :=
      b.move (roll_ok s.mem sp o).2 (by rw [len];decide)
    refine chain (call64 x t sp (sp+o) sp (sp+(o+64)) (128*i) 2304 ret tp t4 (t7.trans h15)
      t6 (t2.trans h14) t1 t8 mt lo (by omega) lr (by omega) (by omega) hi (by omega)
      (by omega) (by omega) (by omega)
      (ex.access (by omega) (by omega)) (ex.access (by omega) (by omega))
      (accessible_read_of_write _ (ex.access (by omega) (by omega)))
      (accessible_read_of_write _ (ex.access (by omega) (by omega))) ex.rom bank len) ?_
    rintro u up ⟨u4,g,fu,bu⟩
    have h : MemFrame s.mem u.mem (wide sp o) := f.trans fu (by simp [wide];intros;omega)
    have bd : Bank u.mem (sp+o) (run v msg (i+1)) := by
      rw [bytes_frame f _ _ (by simp;omega),block_eq data (by omega : 128*i+128≤128*nb)] at bu
      rw [Digest.D64.succ]; exact bu
    have eu := e.pass h (by simp [wide];omega)
    have cu := c.trans (Carry.of_saved g)
    refine (ih eu (by omega) up u4 (fun _ => g.r12.trans t12)
      (cu.2.2.2.1.trans h14) (cu.2.2.2.2.trans h15) bd
      ((bytes_frame h _ _ (by simp [wide])).trans data)).mono ?_
    rintro y ⟨y4,d,fy,by'⟩
    exact ⟨y4,cu.trans d,h.trans fy (fun _ _ o => ⟨o,o⟩),by'⟩

end Sha.Thash
end HarnessX86.Process
