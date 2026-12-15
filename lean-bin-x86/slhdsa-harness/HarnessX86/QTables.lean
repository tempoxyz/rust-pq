import HarnessX86.QAction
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

def counts (m : Memory) (a l v : Nat) :=
  ∀ j, j<l → m.readLE (a+4*j) 4=v

theorem const_array (r : Rom m) (p v : Nat) (h : 0x200260≤p) (hi : p+268≤0x2034ec)
    (table : readTable (roTail.drop (p-0x200260)) 4 67 =
      (List.replicate 67 (BitVec.ofNat 32 v)).map BitVec.toNat) (hv : v<2^32) :
    counts m p 67 v := by
  intro j hj
  rw [r.eq _ _ (by omega) (by omega),asTable _ _ _ _ table (by simp) h hj,
    getElem!_pos _ _ (by simp [hj]), List.getElem_replicate, BitVec.toNat_ofNat,Nat.mod_eq_of_lt hv]

theorem const0 (r : Rom m) : counts m 0x200388 67 0 :=
  const_array r _ _ (by decide) (by decide) (by decide +kernel) (by decide)

theorem const15 (r : Rom m) : counts m 0x200494 67 15 :=
  const_array r _ _ (by decide) (by decide) (by decide +kernel) (by decide)

theorem const1 (r : Rom m) : counts m 0x2005a0 67 1 :=
  const_array r _ _ (by decide) (by decide) (by decide +kernel) (by decide)


theorem counts.pass {a l v : Nat} (h : counts m a l v) (f : MemFrame m m1 rs)
    (o : Outside a (4*l) rs) : counts m1 a l v := by
  intro j hj
  rw [f.readLE _ _ (o.of_sub (by omega) (by omega)),h j hj]

end Sha.Keys
end HarnessX86.Process
