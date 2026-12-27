import HarnessX86.UConfig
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

def triple (m : Memory) (d a : Nat) :=
  let r := m.writeLE (d+16) 8 (m.readLE (a+16) 8)
  let r := r.writeLE d 16 (m.readLE a 16)
  let r := r.writeLE (d+24) 16 (m.readLE (a+64) 16)
  let r := r.writeLE (d+40) 8 (m.readLE (a+80) 8)
  let r := r.writeLE (d+48) 16 (m.readLE (a+128) 16)
  r.writeLE (d+64) 8 (m.readLE (a+144) 8)

def pair (m : Memory) (d a : Nat) :=
  let r := m.writeLE (d+16) 16 (m.readLE (a+16) 16)
  let r := r.writeLE d 16 (m.readLE a 16)
  let r := r.writeLE (d+48) 16 (m.readLE (a+80) 16)
  r.writeLE (d+32) 16 (m.readLE (a+64) 16)

theorem triple_out (m : Memory) (d a i : Nat) :
    MemFrame m (triple m d (a+64*i+22)) [(d,d+72)] ∧
    outBytes (triple m d (a+64*i+22)) d 72=values m a 24 i 3 := by
  unfold triple
  constructor
  · iterate 6 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  rw [out_join _ d 64 8,out_join _ d 48 16,out_join _ d 40 8,out_join _ d 24 16,out_join _ d 16 8]
  simp (disch := omega) only [out_store,out_stable,out_read]
  change _=outBytes m (a+64*(i+0)+22) 24 ++ (outBytes m (a+64*(i+1)+22) 24 ++
    (outBytes m (a+64*(i+2)+22) 24 ++ []))
  simp only [out_join m _ 16 8,List.append_nil,List.append_assoc,Nat.mul_add,Nat.mul_one,
    Nat.add_zero,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]

theorem pair_out (m : Memory) (d a i : Nat) :
    MemFrame m (pair m d (a+64*i+22)) [(d,d+64)] ∧
    outBytes (pair m d (a+64*i+22)) d 64=values m a 32 i 2 := by
  unfold pair
  constructor
  · iterate 4 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  rw [out_join _ d 48 16,out_join _ d 32 16,out_join _ d 16 16]
  simp (disch := omega) only [out_store,out_stable,out_read]
  change _=outBytes m (a+64*(i+0)+22) 32 ++ (outBytes m (a+64*(i+1)+22) 32 ++ [])
  simp only [out_join m _ 16 16,List.append_nil,List.append_assoc,Nat.mul_add,Nat.mul_one,
    Nat.add_zero,Nat.add_assoc,Nat.reduceAdd]

def Still (s t : State) :=
  t.regs 4=s.regs 4 ∧ t.regs 3=s.regs 3 ∧ t.regs 5=s.regs 5 ∧ t.regs 12=s.regs 12

theorem Still.trans (a : Still s t) (b : Still t u) : Still s u :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩

end Sha.Thash
end HarnessX86.Process
