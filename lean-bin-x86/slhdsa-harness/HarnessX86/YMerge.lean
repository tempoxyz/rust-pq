import HarnessX86.YKids
import HarnessX86.YBase
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

def parentAddress (z : Args) (i h : Nat) : Spec.Adrs :=
  {z.addr.setTypeAndClear Spec.TREE with word2:=h+1,word3:=i}

def pair (c : Code) (z : Args) (m : Memory) :=
  outBytes m (z.sp+c.children) c.size ++ outBytes m (z.sp+c.children+c.size) c.size

def Merge (c : Code) :=
  ∀ (s : State) (p : Spec.Params) (z : Args) (pk : Bytes) (i h : Nat),
    Keys.Params p c.w.q → Env c z (h+1) s.mem → Seed.Cached s.mem z.seed c.size pk →
    s.rip=BitVec.ofNat 64 c.right → s.regs 4=BitVec.ofNat 64 z.sp → tmp c z s i h →
    Info c z s.mem h → s.mem.readLE (z.sp+c.frame) 4=z.layer → i<2^32 → h+1<2^32 →
    ReachesRet image (BitVec.ofNat 64 c.epilogue) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ MemFrame s.mem t.mem (result c z (h+1)) ∧
      outBytes t.mem z.d c.size=Spec.H p pk (parentAddress z i h) (pair c z s.mem)

def addr16 (m : Memory) (z : Args) (i h : Nat) :=
  let m := m.writeLE (z.sp+16) 4 z.layer
  let m := m.writeLE (z.sp+8) 8 z.tree
  let m := m.writeLE (z.sp+20) 8 2
  let m := m.writeLE (z.sp+28) 4 (h+1)
  m.writeLE (z.sp+32) 4 i

def small (z : Args) : SmallPair.Args := ⟨z.sp-360,z.d,z.seed,z.sp+8,z.sp+56,z.sp+72⟩

theorem prep16 (e : Env n16 z (h+1) s.mem)
    (pc : s.rip=0x20a99d#64) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : tmp n16 z s i h) (v : Info n16 z s.mem h) (bi : i<2^32) (bh : h+1<2^32) :
    ReachesRet image 0x20b0e0 s fun t =>
      t.regs 4=BitVec.ofNat 64 (z.sp-8) ∧ SmallPair.Registers (small z) t ∧
      t.mem=(addr16 s.mem z i h).writeLE (z.sp-8) 8 0x20a9d9 := by
  have lo := e.lo
  have high := e.top
  have hl := e.layer
  have ht := e.tree
  have min := floor (h+1)
  have w : s.mem.accessible (z.sp-8) 96 true := e.wr (by omega) (by change _≤z.sp+144+4;omega)
  have rd : s.mem.readLE (z.sp+48) 8=z.d := v.1
  have idx := v.2 rfl
  simp [tmp,n16,Code.size,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16] at r
  obtain ⟨r5,r15,r3,r12,r13,r14⟩ := r
  janus64_run until [0x20b0e0]
  simp [SmallPair.Registers,small,setRegF,addr16,Nat.mod_eq_of_lt hl,
    Nat.mod_eq_of_lt bh,Nat.mod_eq_of_lt bi]
  all_goals repeat' first | constructor | bv_omega | rfl

theorem addr16_ok (e : Env n16 z (h+1) m) (bi : i<2^32) (bh : h+1<2^32) :
    MemFrame m (addr16 m z i h) [(z.sp+8,z.sp+36)] ∧
    adrs (addr16 m z i h) (z.sp+8)=parentAddress z i h := by
  have hl := e.layer
  have ht := e.tree
  unfold addr16
  constructor
  · iterate 5 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  simp only [adrs,Nat.add_assoc,Nat.reduceAdd]
  simp (disch := omega) only [readLE_writeLE_disjoint,readLE_writeLE_self]
  simp (disch := omega) only [Janus.Arm64.Memory.readLE_writeLE_inside,Nat.add_sub_add_left,
    Nat.sub_self]
  rw [Nat.mod_eq_of_lt (show z.layer<256^4 from hl),Nat.mod_eq_of_lt (show z.tree<256^8 from ht),
    Nat.mod_eq_of_lt (show i<256^4 from bi),Nat.mod_eq_of_lt (show h+1<256^4 from bh)]
  try rfl

end Sha.Tree
end HarnessX86.Process
