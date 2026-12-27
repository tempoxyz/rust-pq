import HarnessX86.ROuter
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

theorem feedPos (bs : Bytes) (st : Spec.Keccak.State × Nat) (hp : st.2 < 136) :
    (bs.foldl Spec.Keccak.feed st).2 = (st.2+bs.length)%136 := by
  induction bs generalizing st with
  | nil => simp [Nat.mod_eq_of_lt hp]
  | cons b bs ih =>
    have step : (Spec.Keccak.feed st b).2 = (st.2+1)%136 := by
      unfold Spec.Keccak.feed;simp only;split <;> simp <;> omega
    rw [List.foldl_cons,ih _ (by rw [step];omega),step,List.length_cons,Nat.mod_add_mod,
      Nat.add_assoc,Nat.add_comm 1]

theorem flatLen {f : Nat → Bytes} (n k : Nat) (h : ∀ i, i < k → (f i).length = n) :
    ((List.range k).flatMap f).length = k*n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,ih (fun i hi => h i (by omega))]
    simp [h k (by omega),Nat.succ_mul]

theorem chainLength (p : Spec.Params) (fam : p.family = .shake) (x : Bytes)
    (hx : x.length = p.n) (i k : Nat) (pk : Bytes) (a : Spec.Adrs) :
    (Spec.chain p x i k pk a).length = p.n := by
  cases k with
  | zero => exact hx
  | succ k => simp [Spec.chain,List.range_succ,Spec.F,fam]

theorem Body.finalPos (h : Body r) (d : Static r z s.mem ptr ds pk sig)
    (p : Spec.Params) (prof : Profile r p) (pos : s.mem.readLE (z.sp+r.acc+200) 8 = r.n+32)
    (feed : sponge t.mem (z.sp+r.acc) =
      ((List.range r.count).flatMap (chainVal p z pk sig ds)).foldl Spec.Keccak.feed (sponge s.mem (z.sp+r.acc))) :
    t.mem.readLE (z.sp+r.acc+200) 8 = lastPos r := by
  have ln : ((List.range r.count).flatMap (chainVal p z pk sig ds)).length = r.count*r.n := by
    refine flatLen _ _ (fun i hi => ?_)
    unfold chainVal
    have lim := Nat.mul_le_mul_right r.n (show i+1 ≤ r.count from hi)
    rw [Nat.succ_mul] at lim
    have len : (Spec.block p sig i).length = p.n := by
      rw [Spec.block,List.length_take,List.length_drop,← d.data,out_len,prof.width,Nat.min_eq_left (by omega)]
    exact (chainLength _ prof.family _ len _ _ _ _).trans prof.width
  have hp : (sponge s.mem (z.sp+r.acc)).2 = r.n+32 := pos
  have le := h.layout.size
  have out := congrArg Prod.snd feed
  simp only [feedPos _ _ (by rw [hp];omega),hp,ln] at out
  exact out

theorem wotsEq (p : Spec.Params) (z : Args) (sig msg pk : Bytes) (prof : Profile r p)
    {st : Spec.Keccak.State × Nat}
    (e : st = ((List.range r.count).flatMap (chainVal p z pk sig (Spec.wotsDigits p msg))).foldl
      Spec.Keccak.feed (mix (pk ++ (Spec.wotsPkAdrs z.address).bytes))) :
    Spec.Keccak.squeeze (Spec.Keccak.finalize st) 0 r.n = Spec.wotsPkFromSig p sig msg pk z.address := by
  rw [e]
  simp only [Spec.wotsPkFromSig,Spec.T,prof.family,prof.width,prof.size,Spec.shake256,mix,List.foldl_append]
  rfl

end Recovery
end HarnessX86.Process
