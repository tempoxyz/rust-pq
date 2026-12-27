import HarnessX86.DigitsSum
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Digits
open Arena
variable {z : D} {s t u : State} {m m1 : Memory} {sp d a n ret ptr cap off i k : Nat} {ds : List Nat} {xs : Bytes}
variable {origin last old : Nat}

structure Checksum (z : D) : Prop where
  start : InitSum z
  pair : Sum z
  small : 0 < z.n ∧ z.n ≤ 32

theorem sumCode16 : Checksum d16 := ⟨init16,sum16,by decide⟩
theorem sumCode24 : Checksum d24 := ⟨init24,sum24,by decide⟩
theorem sumCode32 : Checksum d32 := ⟨init32,sum32,by decide⟩

theorem subtotal (ds : List Nat) (b : ∀ x ∈ ds, x ≤ 15) (i : Nat) (h : i+2 ≤ ds.length) :
    total (ds.take (i+2)) =
      total (ds.take i)+30-ds[i]'(by omega)-ds[i+1]'(by omega) := by
  have sm := sum_le (ds.take i) (fun x hx => b x (List.mem_of_mem_take hx))
  simp only [total,List.length_take,Nat.min_eq_left (by omega : i ≤ ds.length),
    Nat.min_eq_left h] at sm ⊢
  rw [sum_take_succ _ (i+1) (by omega),sum_take_succ _ i (by omega)]
  omega

theorem Checksum.loop (c : Checksum z) (ptr : Nat) (ds : List Nat)
    (l : ds.length = 2*z.n) (b : ∀ x ∈ ds, x ≤ 15) (hi : ptr+4*(2*z.n) ≤ 2^47) (k : Nat) :
    ∀ (s : State) (i : Nat), i+2*k = 2*z.n →
      s.rip = BitVec.ofNat 64 (if i=2*z.n then z.pack else z.sumHead) →
      s.regs 0 = BitVec.ofNat 64 (2*z.n) → s.regs 1 = BitVec.ofNat 64 ptr →
      s.regs 2 = BitVec.ofNat 64 i → s.regs 5 = BitVec.ofNat 64 (total (ds.take i)) →
      s.mem.accessible ptr (4*(2*z.n)) false → Values s.mem ptr ds →
      ReachesRet image (BitVec.ofNat 64 z.pack) s fun t =>
        t.regs 4 = s.regs 4 ∧ t.regs 5 = BitVec.ofNat 64 (total ds) ∧ t.mem = s.mem := by
  induction k with
  | zero =>
    intro s i eq pc _ _ _ h5 _ _
    rw [ite_eq_left (by omega : i=2*z.n)] at pc
    rw [List.take_of_length_le (by omega)] at h5
    exact ReachesRet.done pc ⟨rfl,h5,rfl⟩
  | succ k ih =>
    intro s i eq pc r0 r1 r2 r5 rd v
    have sm := c.small.2
    have li : i < ds.length := by omega
    have lj : i+1 < ds.length := by omega
    have bd : total (ds.take i) ≤ 960 := by unfold total;rw [List.length_take];omega
    rw [ite_eq_right (by omega : i≠2*z.n)] at pc
    refine chain (c.pair s ptr i ds[i] ds[i+1] _ pc r0 r1 r2 r5 (by omega) hi rd (v i li)
      (by rw [show ptr+4*i+4 = ptr+4*(i+1) by omega];exact v _ lj)
      (b _ (List.getElem_mem li)) (b _ (List.getElem_mem lj)) bd) ?_
    rintro t tp ⟨t4,t0,t1,t2,t5,mt⟩
    refine (ih t (i+2) (by omega) tp (t0.trans r0) (t1.trans r1) t2
      (by rw [subtotal ds b i (by omega)];exact t5)
      (by rw [mt];exact rd) (by rw [mt];exact v)).mono ?_
    rintro u ⟨u4,u5,mu⟩
    exact ⟨u4.trans t4,u5,mu.trans mt⟩

theorem Checksum.run (c : Checksum z) (s : State) (sp origin ptr cap off : Nat) (ds : List Nat)
    (l : ds.length = 2*z.n) (b : ∀ x ∈ ds, x ≤ 15)
    (v : VecState s.mem sp origin ptr cap off ds) (pc : s.rip = BitVec.ofNat 64 z.sums)
    (h4 : s.regs 4 = BitVec.ofNat 64 sp) :
    ReachesRet image (BitVec.ofNat 64 z.pack) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 5 = BitVec.ofNat 64 (total ds) ∧
      Words u.mem (sp+32) ptr cap off ds ∧ MemFrame s.mem u.mem [(sp+32,sp+56)] := by
  have e := v.space
  have lo := e.lo
  have bot : cursor+8 ≤ bssEnd := by decide
  have top : cursor < 2^47 := by decide
  have sz := v.words.fits
  have mn := c.small.1
  have cap0 : 0 < cap := by omega
  have p := v.words.right e.pool cap0
  refine chain (c.start s sp ptr pc h4 e.align e.hi (e.wr (by omega) (by omega)) v.words.pointer
    (v.words.len.trans l)) ?_
  rintro t tp ⟨t4,t0,t1,t2,t5,mt⟩
  rw [← l] at mt
  obtain ⟨ft,wt⟩ := Words_moved v.words e.pool cap0 (d:=sp+32) (by omega)
  rw [← mt] at ft wt
  refine (c.loop ptr ds l b (by omega) z.n t 0 (by omega)
    (by rw [ite_eq_right (by omega : 0≠2*z.n)];exact tp) t0 t1 t2 t5
    (by rw [ft.accessible];exact e.pool.rd (by omega) (by omega)) wt.values).mono ?_
  rintro u ⟨u4,u5,mu⟩
  exact ⟨u4.trans t4,u5,mu.symm ▸ wt,by rw [mu];exact ft⟩

end Digits
end HarnessX86.Process
