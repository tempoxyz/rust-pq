import HarnessX86.BConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

def Shrink (q : Site) : Prop :=
  ∀ (s : State) (z : Args) (i j b x p cap : Nat), s.rip = BitVec.ofNat 64 q.take →
    Full q z s i j b x p → z.a ≤ 14 → z.a ≤ b → b < z.a+8 → x < 2^32 → i ≤ cap → cap ≤ 128 →
    z.sp+q.d+24 ≤ 2^47 → s.mem.accessible (z.sp+q.d) 8 false → s.mem.readLE (z.sp+q.d) 8 = cap →
    ReachesRet image (BitVec.ofNat 64 (if i=cap then q.grow else q.put)) s fun t =>
      Pending q z t i j (b-z.a) x p (x >>> (b-z.a)) ∧ t.mem = s.mem

def Store (q : Site) : Prop :=
  ∀ (s : State) (z : Args) (i j b x p y : Nat), s.rip = BitVec.ofNat 64 q.put →
    Pending q z s i j b x p y → Spill q z s.mem → i < z.k → z.k ≤ 35 → z.a ≤ 14 → y < 2^32 →
    bssEnd ≤ z.sp → z.sp+q.extent ≤ 2^47 → p+4*i+4 ≤ cursor →
    s.mem.accessible z.sp q.extent true → s.mem.accessible (p+4*i) 4 true →
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.k then q.done else q.head)) s fun t =>
      Head q z t (i+1) j b x p ∧ t.mem = pushWord s.mem (z.sp+q.d) p i (y%2^z.a)

def Grow (q : Site) : Prop :=
  ∀ (s : State) (sp : Nat), s.rip = BitVec.ofNat 64 q.grow → s.regs 4 = BitVec.ofNat 64 sp →
    8 ≤ sp → sp ≤ 2^47 → s.mem.accessible (sp-8) 8 true →
    ReachesRet image 0x208990 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+q.d) ∧
      saved s t ∧ t.mem = s.mem.writeLE (sp-8) 8 q.resume

def Resume (q : Site) : Prop :=
  ∀ (s t : State) (z : Args) (i j b x p y f : Nat), t.rip = BitVec.ofNat 64 q.resume →
    Pending q z s i j b x p y → saved s t → t.regs 4 = BitVec.ofNat 64 z.sp →
    Spill q z t.mem → z.a ≤ 14 → z.sp+q.extent ≤ 2^47 → t.mem.accessible z.sp q.extent true →
    t.mem.readLE (z.sp+q.d+8) 8 = f →
    ReachesRet image (BitVec.ofNat 64 q.put) t fun u => Pending q z u i j b x f y ∧ u.mem = t.mem

theorem flatten (x y : Nat) (h : x < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 x) >>> y = BitVec.ofNat 64 (x >>> y) := by
  apply BitVec.eq_of_toNat_eq
  have sk := Nat.shiftRight_le x y
  simp only [BitVec.toNat_ushiftRight,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt (by omega : x < 2^64),Nat.mod_eq_of_lt (by omega : x >>> y < 2^64)]

theorem maskDigit (z : Args) (y : Nat) (a : z.a ≤ 14) (h : y < 2^32) :
    (y%4294967296 &&& z.mask%4294967296)%4294967296 = y%2^z.a := by
  have b := Nat.pow_le_pow_right (by decide : 0<2) a
  have l := Nat.mod_lt y (Nat.two_pow_pos z.a)
  unfold Args.mask
  rw [Nat.mod_eq_of_lt (show y < 4294967296 from h),Nat.mod_eq_of_lt (by omega : 2^z.a-1 < 4294967296),
    Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem zext32 {n : Nat} (hi : n < 2^32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 n) = BitVec.ofNat 64 n := by bv_omega

theorem shrOffset {a b : Nat} (h : a ≤ b) (_l : a ≤ 14) (u : b < a+8) :
    (4294967296-a%4294967296+b%4294967296)%32 = b-a := by omega

macro "b_shrink " q:term " at " gr:num put:num : tactic => `(tactic| (
  rintro s z i j b x p cap pc ⟨⟨⟨h4,hi,hj,hb,hx,hs⟩,hp,hm,hr,hl,hk⟩,ha⟩ up lb ub xl le cl top rd rc
  simp [$q:term] at hi hj hb hx hs hm hr hl hk ha top rd rc ⊢
  janus64_run until [$gr,$put]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨⟨⟨⟨h4,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_,?_⟩,rfl⟩
    all_goals simp [setRegF,h4,hi,hj,hb,hx,hs,hp,hm,hr,hl,hk,ha]
    all_goals first
      | (rw [shrOffset lb up ub];exact flatten _ _ xl)
      | (have bx : b=z.a := by have := shrOffset lb up ub;omega
         rw [bx,Nat.sub_self,Nat.shiftRight_zero];exact zext32 xl)
      | bv_omega))

macro "b_store " q:term " at " fin:num hd:num : tactic => `(tactic| (
  rintro s z i j b x p y pc ⟨⟨⟨h4,hi,hj,hb,hx,hs⟩,hp,hm,hr,hl,hk⟩,hy,ha⟩ ⟨sa,_,_,_,sk⟩ lt kk aa yl lo top bd hw hd
  have lim : cursor < 2^47 := by decide
  have bot : cursor+8 ≤ bssEnd := by decide
  have pw : s.mem.accessible (p+i*4) 4 true := by rw [Nat.mul_comm i];exact hd
  simp [$q:term] at hi hj hb hx hs hm hr hl hk hy ha sa sk top hw ⊢
  janus64_run until [$fin,$hd]
  all_goals
    split <;> first | apply ReachesRet.done rfl | omega
    refine ⟨⟨⟨⟨h4,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
    all_goals simp [setRegF,h4,hi,hj,hb,hx,hs,hp,hm,hr,hl,hk,hy,ha,pushWord]
    all_goals first | (rw [maskDigit z y aa yl,Nat.mul_comm i 4] <;> rfl) | (exact zext32 (by omega))))
theorem shrinkRec16 : Shrink rec16 := by b_shrink rec16 at 0x21b095 0x21b042
theorem shrinkRec24 : Shrink rec24 := by b_shrink rec24 at 0x21e625 0x21e5c5
theorem shrinkRec32 : Shrink rec32 := by b_shrink rec32 at 0x221f55 0x221f02
theorem storeRec16 : Store rec16 := by b_store rec16 at 0x21b0b2 0x21b05d
theorem storeRec24 : Store rec24 := by b_store rec24 at 0x21e64b 0x21e5e3
theorem storeRec32 : Store rec32 := by b_store rec32 at 0x221f72 0x221f1d

end BaseB
end HarnessX86.Process
