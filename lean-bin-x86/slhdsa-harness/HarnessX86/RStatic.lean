import HarnessX86.RPoint
import HarnessX86.Digits
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

variable {ptr : Nat} {ds : List Nat} {pk sig msg : Bytes}

structure Profile (r : R) (p : Spec.Params) : Prop where
  family : p.family = .shake
  width : p.n = r.n
  lg : p.lgw = 4
  l1 : p.len1 = 2*p.n
  l2 : p.len2 = 3

theorem Profile.size {p : Spec.Params} (d : Profile r p) : p.len = r.count := by
  rw [Spec.Params.len,d.l1,d.l2,d.width];rfl

theorem Profile.word {p : Spec.Params} (d : Profile r p) : p.w = 16 := by
  simp [Spec.Params.w,d.lg]

structure Static (r : R) (z : Args) (m : Memory) (ptr : Nat) (ds : List Nat) (pk sig : Bytes) : Prop where
  pre : Constants r z m
  digits : m.readLE (z.sp+r.dp) 8 = ptr
  len : m.readLE (z.sp+r.dlen) 8 = r.count
  blocks : m.readLE (z.sp+r.safe) 8 = r.count+z.hp
  sigLoc : r.n=24 → m.readLE (z.sp+48) 8 = z.sig
  vals : Arena.Values m ptr ds
  length : ds.length = r.count
  small : ∀ x ∈ ds, x ≤ 15
  rd : m.accessible ptr (4*r.count) false
  bd : ptr+4*r.count ≤ Arena.cursor
  read : m.accessible z.sig (r.count*r.n) false
  top : z.sig+r.count*r.n ≤ 2^47
  sep : z.sig+r.count*r.n ≤ z.sp-1024 ∨ z.sp+r.frame+20 ≤ z.sig
  data : outBytes m z.sig (r.count*r.n) = sig
  key : outBytes m z.seed r.n = pk
  lim : r.count+z.hp < 256

theorem Static.pass (d : Static r z m ptr ds pk sig) (c : Phase r) (e : Space r z m)
    (f : MemFrame m m1 (rowWrites r z.sp)) : Static r z m1 ptr ds pk sig := by
  have a := d.sep
  have b := e.seedApart
  have l := e.lo
  have bd := d.bd
  have fr : r.frame = r.acc+264 := rfl
  have bound : Arena.cursor < bssEnd := by decide
  have fm := lane_top c.layout c.protectedSlots f
  obtain ⟨ob,ot,op,ol,oc,os,_⟩ := c.protectedSlots.keep z.sp
  refine ⟨⟨(f.readLE _ _ (ob.of_sub (by omega) (by omega))).trans d.pre.layer,
    (f.readLE _ _ ot).trans d.pre.tree,(f.readLE _ _ (ob.of_sub (by omega) (by omega))).trans d.pre.node⟩,
    (f.readLE _ _ op).trans d.digits,(f.readLE _ _ ol).trans d.len,(f.readLE _ _ oc).trans d.blocks,
    fun h => (f.readLE _ _ (os h)).trans (d.sigLoc h),d.vals.pass fm ?_,d.length,d.small,
    (f.accessible _ _ _).trans d.rd,d.bd,(f.accessible _ _ _).trans d.read,d.top,d.sep,
    (bytes_frame fm _ _ (by simp;omega)).trans d.data,(bytes_frame fm _ _ (by simp;omega)).trans d.key,d.lim⟩
  rw [d.length];simp;omega

theorem Static.cell (d : Static r z s.mem ptr ds pk sig) (e : Space r z s.mem) (c : Core r z s i)
    (ix : Index r s z.sp z.sig i (r.count+z.hp)) (lt : i < r.count) :
    Cell r z s ptr i ds[i]! := by
  have h : i < ds.length := d.length.symm ▸ lt
  have b := d.bd
  have : Arena.cursor < bssEnd := by decide
  have lo := e.lo
  have top := d.top
  have sep := d.sep
  have lim := Nat.mul_le_mul_right r.n (show i+1 ≤ r.count from lt)
  rw [Nat.add_mul,Nat.one_mul] at lim
  have hf : r.frame = r.acc+264 := rfl
  refine ⟨c,ix,d.pre,d.digits,by rw [d.vals i h];simp [h],
    accessible_mono _ d.rd (by omega) (by omega),by omega,
    accessible_mono _ d.read (by omega) (by omega),by omega,by omega,
    by simp only [List.getElem!_eq_getElem?_getD,List.getElem?_eq_getElem h]; exact d.small _ (List.getElem_mem h),
    lt,d.lim⟩

def chainVal (p : Spec.Params) (z : Args) (pk sig : Bytes) (ds : List Nat) (i : Nat) :=
  Spec.chain p (Spec.block p sig i) ds[i]! (p.w-1-ds[i]!) pk {z.address with word2 := i}

theorem Static.endpoint (d : Static r z m ptr ds pk sig)
    (p : Spec.Params) (prof : Profile r p) (lt : i < r.count) :
    Recovery.endpoint r z m p i ds[i]! = chainVal p z pk sig ds i := by
  have hi := Nat.mul_le_mul_right r.n (show i+1 ≤ r.count from lt)
  rw [Nat.add_mul,Nat.one_mul] at hi
  rw [Recovery.endpoint,chainVal,Spec.block,d.key,← d.data,prof.word,prof.width]
  rw [← Arena.out_drop _ _ _ _ (by omega),← Arena.out_take _ _ _ _ (by omega)]

end Recovery
end HarnessX86.Process
