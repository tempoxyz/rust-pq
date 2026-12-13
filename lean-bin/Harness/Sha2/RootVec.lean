/- The SHA-2 routines append fixed-size slices to a byte vector on the
   monotone arena. Keep the old allocations, current live bytes and capacity
   slack separate. None of these assertions assumes success of the allocator. -/
import Harness.Sha2.Release
import Harness.Sha2.Forest
import Harness.Keep

open Arm64 ProofLib Harness.Alloc Harness.MemOps
namespace Harness.Sha2.RootVec
arm64_proof_prelude

structure Block where
  ptr : BitVec 64
  cap : Nat
  base : Nat
  top : Nat

def empty (start : Nat) : Block := ⟨1#64,0,start,start⟩
def grow (z : Block) (c : Nat) : Block := ⟨newPtr1 z.top,c,z.top,z.top+c⟩

/-- Geometric growth bounds the total arena consumption by twice the last capacity. -/
structure Ok (start n len : Nat) (z : Block) : Prop where
  room : len ≤ z.cap
  cap : z.cap ≤ 2*len
  used : z.top ≤ start + 2*z.cap
  base : start ≤ z.base
  top : z.top = z.base + z.cap
  data : (z.cap = 0 ∧ z.ptr = 1#64 ∧ z.base = start) ∨ (n ≤ z.cap ∧ z.ptr = newPtr1 z.base)

variable {start n len : Nat} {z : Block}

theorem ok_empty (start n : Nat) : Ok start n 0 (empty start) :=
  ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩

theorem Ok.budget (h : Ok start n len z) : z.top ≤ start+4*len := by
  have := h.cap;have := h.used;omega

theorem Ok.noGrow (h : Ok start n len z) (hroom : len+n ≤ z.cap) : Ok start n (len+n) z :=
  ⟨hroom,by have := h.cap;omega,h.used,h.base,h.top,h.data⟩

theorem Ok.next (h : Ok start n len z) (hfull : z.cap < len+n)
    (hmin : n ≤ z.cap) : Ok start n (len+n) (grow z (2*z.cap)) := by
  have := h.room;have := h.used;have := h.top;have := h.base
  exact ⟨by change len+n ≤ 2*z.cap;omega,by change 2*z.cap ≤ 2*(len+n);omega,
    by simp only [grow];omega,by simp only [grow];omega,rfl,
    Or.inr ⟨by change n ≤ 2*z.cap;omega,rfl⟩⟩

def header (v : BitVec 64) (z : Block) : SepProp :=
  (v ↦₆₄ BitVec.ofNat 64 z.cap) ∗ ((v + 8#64) ↦₆₄ z.ptr)

def area (start len : Nat) (z : Block) (bs : List (BitVec 8)) : SepProp :=
  (z.ptr ↦ₛ bs) ∗ memRegion (z.ptr + BitVec.ofNat 64 len) (z.cap-len) ∗
  memRegion (newPtr1 start) (z.base-start)

def live (v : BitVec 64) (start len : Nat) (z : Block) (bs : List (BitVec 8)) : SepProp :=
  header v z ∗ area start len z bs ∗ HeapAt z.top

theorem initial (v : BitVec 64) (start : Nat) :
    live v start 0 (empty start) [] =
      (v ↦₆₄ 0#64) ∗ ((v+8#64) ↦₆₄ 1#64) ∗ HeapAt start := by
  simp only [live,header,area,empty,pointsToBytes_nil,Nat.sub_self,memRegion_zero,
    emp_sepConj,sepConj_assoc]

theorem free (bs : List (BitVec 8)) (h : Ok start n len z) (hl : 0 < len)
    (hbs : bs.length = len) (he : z.top ≤ 0x1000000) :
    area start len z bs ⊢ memRegion (newPtr1 start) (z.top-start) := by
  have h0 := h.base
  have h1 := h.top
  have h2 := h.room
  have hp : z.ptr = newPtr1 z.base := (h.data.resolve_left (by intro hh;omega)).2
  unfold area
  rw [← sepConj_assoc,sepConj_comm]
  refine Entails.trans (sepConj_mono_right (Buf.release _ _ _ _ hbs h2 (by omega))) ?_
  rw [hp,← Buf.join start z.base z.top h0 (by omega) he,show z.top-z.base = z.cap by omega]
  exact Entails.refl _

/-- The current slice is split into the push destination and the remaining slack. -/
theorem slack (p : BitVec 64) (c len n : Nat) (h : len+n ≤ c) (hc : c ≤ 0x1000000) :
    memRegion (p + BitVec.ofNat 64 len) (c-len) =
    memRegion (p + BitVec.ofNat 64 len) n ∗
    memRegion (p + BitVec.ofNat 64 (len+n)) (c-(len+n)) := by
  rw [memRegion_split_le _ n _ (by omega) (by omega),BitVec.add_assoc,← BitVec.ofNat_add,
    show c-len-n = c-(len+n) by omega]

/-- The actual call to do_reserve. A fresh vector starts at n; an existing
allocation at least one slice long doubles. The data may have unused slack. -/
theorem reserve (hmc : MemcpyOk) (s : State) (v : BitVec 64) (bs : List (BitVec 8))
    (start len n : Nat) (z : Block) (h : Ok start n len z)
    (hn : 8 ≤ n) (hbs : bs.length = len) (hfull : z.cap < len+n)
    (hfit : start + 4*(len+n) ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (lr : s.readReg64 .lr = ret) (x0 : s.readReg64 .x0 = v)
    (x1 : s.readReg64 .x1 = BitVec.ofNat 64 len)
    (x2 : s.readReg64 .x2 = BitVec.ofNat 64 n)
    (x3 : s.readReg64 .x3 = 1#64) (x4 : s.readReg64 .x4 = 1#64)
    (next : ∀ (t : State) (z' : Block), Ok start n (len+n) z' →
      t.pc = ret → t.status = .Running → t.spAligned = true → t.sp = s.sp →
      CalleeSavedPreserved s t →
      SepWP Harness.Text.textProg target t
        (live v start len z' bs ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (live v start len z bs ∗ stackFrameAt s.sp 112 ∗ F) post := by
  have h0 := h.base
  have h1 := h.top
  have h2 := h.room
  have h3 := h.used
  rcases h.data with ⟨hz,hp,ho⟩ | ⟨hm,hp⟩
  · have el : len = 0 := by omega
    have e : z = empty start := by
      cases z; simp only [empty, Block.mk.injEq] at *;exact ⟨hp,hz,ho,by omega⟩
    have ed : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst z; subst bs; subst len
    rw [initial,sepConj_assoc,sepConj_assoc]
    refine Buf.fresh hmc s v n start hn (by omega) F ret target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_
    intro t tp tr ta ts ct
    have hv : Ok start n (0+n) (grow (empty start) n) := by
      exact ⟨by simp [grow],by simp [grow];omega,by simp [grow,empty];omega,Nat.le_refl _,rfl,Or.inr ⟨Nat.le_refl _,rfl⟩⟩
    refine Sched.pre_eq ?_ (next t _ hv tp tr ta ts ct)
    simp only [live,area,header,grow,empty,pointsToBytes_nil,Nat.sub_self,Nat.sub_zero,
      BitVec.add_zero,memRegion_zero,emp_sepConj,sepConj_assoc]
  · unfold live header area
    refine Sched.pre_eq ?_ (Buf.double hmc s v z.ptr bs z.cap len n z.top hbs (by omega)
      h2 (by omega) (by omega) (memRegion (newPtr1 start) (z.base-start) ∗ F)
      ret target post hpc hrun hal lr x0 x1 x2 x3 x4 ?_)
    · ac_rfl
    intro t tp tr ta ts ct
    refine Sched.pre_eq ?_ (next t _ (h.next hfull hm) tp tr ta ts ct)
    simp only [live,header,area,grow]
    rw [← Buf.join start z.base z.top h0 (by omega) (by omega),
      show z.top-z.base = z.cap by omega,hp]
    ac_rfl

end Harness.Sha2.RootVec
