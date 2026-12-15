import HarnessX86.ZNonce
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

theorem Step.loop (c : Step v) (l : Layout v) (sp : Nat) (lo : bssEnd≤sp)
    (top : sp+v.acc+208≤2^47) (n : Nat) :
    ∀ (s : State) (i pos : Nat), i+n=v.n → pos+n<136 →
    s.rip=BitVec.ofNat 64 (if i=v.n then v.negEnd else v.neg) →
    s.regs 4=BitVec.ofNat 64 sp → AtNonce v s i → s.regs 0=BitVec.ofNat 64 pos →
    s.mem.accessible (sp+v.acc) 208 true → s.mem.accessible v.nonce v.n false →
    s.mem.readLE (sp+v.acc+200) 8=pos →
    ReachesRet image (BitVec.ofNat 64 v.negEnd) s fun t =>
      t.regs 0=BitVec.ofNat 64 (pos+n) ∧ held 12 s t ∧
      MemFrame s.mem t.mem [(sp+v.acc,sp+v.acc+208)] ∧
      t.mem.readLE (sp+v.acc+200) 8=pos+n ∧
      sponge t.mem (sp+v.acc)=(outBytes s.mem (v.nonce+i) n).foldl Spec.Keccak.feed (sponge s.mem (sp+v.acc)) := by
  have last : v.nonce+v.n≤bssEnd := by have := l.input;unfold Z.nonce;omega
  induction n with
  | zero =>
    intro s i pos h _ pc _ _ h0 _ _ hm
    rw [ite_eq_left (by omega : i=v.n)] at pc
    exact ReachesRet.done pc ⟨h0,fun _ _ _ => rfl,MemFrame.refl _ _,hm,rfl⟩
  | succ n ih =>
    intro s i pos h b pc h4 idx h0 wr rd hm
    rw [ite_eq_right (by omega : i≠v.n)] at pc
    refine chain (c s sp i pos pc h4 idx h0 (by omega) (by omega) top wr rd hm) ?_
    rintro t tp ⟨t0,ti,k,mt⟩
    have f : MemFrame s.mem t.mem [(sp+v.acc,sp+v.acc+208)] := by
      rw [mt];exact feedAt_frame _ _ _ _ (by omega)
    have tpos : t.mem.readLE (sp+v.acc+200) 8=pos+1 := by
      rw [mt,feedAt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
    refine (ih t (i+1) (pos+1) (by omega) (by omega) tp ((k 4 (by decide) (by decide)).trans h4) ti t0
      (by rw [f.accessible];exact wr) (by rw [f.accessible];exact rd) tpos).mono ?_
    rintro u ⟨u0,ku,fu,upos,res⟩
    rw [show pos+n.succ=pos+1+n by omega]
    refine ⟨u0,k.trans ku,f.trans fu (fun _ _ h => ⟨h,h⟩),upos,?_⟩
    rw [res,← Nat.add_assoc v.nonce i,bytes_frame f _ _ (by simp;omega),mt,
      feedAt_ok _ _ _ _ (by omega) hm,out_cons,List.foldl_cons]

end PrfMsg
end HarnessX86.Process
