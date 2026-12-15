import HarnessX86.QSk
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

structure Format where
  q : Variant
  buf : Nat
  localSz : Nat
  frame : Nat
  push : List Nat
  cleared : Nat
  start : Nat
  stop : Nat
  compress : Nat
  result : Nat
  leave : Nat
  clr : Nat
  total : Nat

def u16 : Format :=
  ⟨q16,56,952,1008,[3,12,13,14,15,5],0x20aca1,0x20ace4,0x20af25,0x20af37,0x20b0a3,0x20b0c1,616,640⟩

def u24 : Format :=
  ⟨q24,136,2440,2480,[3,12,14,15],0x21126f,0x2112d0,0x211324,0x211336,0x2115c3,0x2115e5,2282,1280⟩

def u32 : Format :=
  ⟨q32,128,2432,2480,[3,12,13,14,15],0x217aa4,0x217b00,0x217b4a,0x217b5c,0x217fe9,0x218017,2280,2304⟩

def Format.r (w : Format) := w.buf+22
def Format.data (w : Format) := w.q.n*w.q.l
def Format.gap (w : Format) := w.total-(w.data+25)
def Format.high (w : Format) := w.buf-64
def Format.dig (w : Format) := w.q.n≠16
def Format.loc (w : Format) (z : Args) := z.sp+w.buf
def Format.slice (w : Format) (z : Args) :=
  [(z.sp-1400,z.sp+w.localSz)]
def Format.cover (w : Format) (z : Args) :=
  [(z.sp-1400,z.sp+w.frame),(z.dst,z.dst+w.q.n)]

def Real (w : Format) := w=u16 ∨ w=u24 ∨ w=u32
variable {w : Format}

structure Layout (w : Format) : Prop where
  known : Known w.q
  sz : w.localSz+8*w.push.length+8=w.frame
  off : w.buf+22+w.clr≤w.localSz
  data : w.data+1+w.gap≤w.clr
  endEq : w.data+25+w.gap=w.total
  fit : w.buf+w.total≤w.localSz
  nonempty : 22≤w.total
  bufLo : 56≤w.buf
  clear : w.cleared<2^47
  width : w.q.n≤32

theorem layout (h : Real w) : Layout w := by
  rcases h with rfl|rfl|rfl <;> constructor <;>
    first | (unfold Known;first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl))
          | decide +kernel

/-- In thash_values, the source slot contains the block array. -/
structure Space (w : Format) (z : Args) (m : Memory) : Prop extends
    Room w.q z m w.q.n 1400 w.frame where
  full : z.sk+4288≤2^47
  away : z.sp+w.frame≤z.sk ∨ z.sk+4288≤z.sp-1400
  read : m.accessible z.sk 4288 false

theorem Space.pass (e : Space w z m) (f : MemFrame m m1 rs)
    (o : Outside 0x200000 0x27db0 rs) : Space w z m1 :=
  ⟨e.toRoom.pass f o,e.full,e.away,(f.accessible _ _ _).trans e.read⟩

def values (m : Memory) (a n first k : Nat) :=
  (List.range k).flatMap fun j => outBytes m (a+64*(first+j)+22) n

theorem vals_len (m : Memory) (a n first k : Nat) :
    (values m a n first k).length=n*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold values at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih,List.flatMap_singleton,out_len,Nat.mul_succ]

theorem vals_add (m : Memory) (a n first i j : Nat) :
    values m a n first (i+j)=values m a n first i ++ values m a n (first+i) j := by
  simp [values,List.range_add,List.flatMap_append,List.flatMap_map,Nat.add_assoc]

theorem vals_pass (f : MemFrame m m1 rs) (o : Outside a 4288 rs) (hn : n≤32)
    (hi : i+k≤67) : values m1 a n i k=values m a n i k := by
  unfold values
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  exact bytes_frame f _ _ (o.of_sub (by omega) (by omega))

def get (w : Format) (z : Args) (m : Memory) := values m z.sk w.q.n 0 w.q.l

def argRegs (z : Args) (s : State) :=
  s.regs 7=BitVec.ofNat 64 z.dst ∧ s.regs 6=BitVec.ofNat 64 z.ctx ∧
  s.regs 2=BitVec.ofNat 64 z.addr ∧ s.regs 1=BitVec.ofNat 64 z.sk

end Sha.Thash
end HarnessX86.Process
