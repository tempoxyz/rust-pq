import HarnessX86.FRow
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Forest
open Janus.Arm64 (revBytesNat)
open Arena
variable {f : F} {l : Lane} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j x a k h pos ptr off : Nat}
  {p : Spec.Params} {md pk sig : Bytes} {rs : List (Nat × Nat)} {ds : List Nat}

def roots (p : Spec.Params) (addr : Spec.Adrs) (pk sig : Bytes) (ds : List Nat) (k : Nat) :=
  (List.range k).flatMap (value p addr pk sig ds)

def endPos (f : F) (k : Nat) := (f.n+32+k*f.n)%136

theorem Trees.loop (b : Trees f) (v : Env f z s.mem ptr ds) (h : AtHead f z s 0)
    (pc : s.rip = BitVec.ofNat 64 f.head) (prof : Profile f p z)
    (pos : s.mem.readLE (z.sp+f.acc+200) 8 = f.n+32) (k : Nat) (bound : k ≤ z.k) :
    ReachesRet image (BitVec.ofNat 64 (if k=z.k then f.finish else f.head)) s fun t =>
      AtHead f z t k ∧ MemFrame s.mem t.mem (rowAreas f z.sp) ∧
      t.mem.readLE (z.sp+f.acc+200) 8 = endPos f k ∧
      sponge t.mem (z.sp+f.acc) =
        (roots p z.address (outBytes s.mem z.seed f.n) (outBytes s.mem z.sig z.len) ds k).foldl
          Spec.Keccak.feed (sponge s.mem (z.sp+f.acc)) := by
  have g := b.tip.path.layout
  have o := b.tip.path.places
  have := v.space.k
  have := g.size
  have := v.space.seedAway
  have := v.space.sigAway
  have fr : f.frame=f.acc+264 := rfl
  induction k with
  | zero =>
    rw [ite_eq_right (by omega : 0≠z.k)]
    exact ReachesRet.done pc ⟨h,MemFrame.refl _ _,by simp [endPos,pos,Nat.mod_eq_of_lt (by omega : f.n+32 < 136)],rfl⟩
  | succ k ih =>
    refine bind (ih (by omega)) ?_
    rintro t tp rt ⟨ht,ft,pt,vt⟩
    rw [ite_eq_right (by omega : k≠z.k)] at tp
    have tv := v.pass g o ft rt
    have tr := wideRows g o ft
    have key := bytes_frame tr z.seed f.n (by simp [work];omega)
    have sig := bytes_frame tr z.sig z.len (by simp [work];omega)
    have small : t.mem.readLE (z.sp+f.acc+200) 8 < 136 := by rw [pt];unfold endPos;omega
    refine (b.row tv ht tp bound prof small).mono ?_
    rintro u ⟨hu,fu,_,vu,len⟩
    refine ⟨hu,ft.trans fu (fun _ _ r => ⟨r,r⟩),?_,?_⟩
    · have up := congrArg Prod.snd vu
      rw [Recovery.feedPos _ _ small,len] at up
      change u.mem.readLE (z.sp+f.acc+200) 8 = (t.mem.readLE (z.sp+f.acc+200) 8 + f.n)%136 at up
      rw [up,pt,endPos,endPos,Nat.succ_mul,Nat.mod_add_mod,Nat.add_assoc]
    · rw [vu,key,sig,vt,roots,roots,List.range_succ,List.flatMap_append,List.foldl_append]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]

def rootsAddr (z : Args) : Spec.Adrs := {z.address.setTypeAndClear Spec.FORS_ROOTS with keypair:=z.kp}

theorem forestEq (v : Profile f p z) (pk sig md : Bytes) {st : Spec.Keccak.State × Nat}
    (h : st = (roots p z.address pk sig (Spec.base2b md z.a z.k) z.k).foldl Spec.Keccak.feed
      (mix (pk ++ (rootsAddr z).bytes))) :
    Spec.Keccak.squeeze (Spec.Keccak.finalize st) 0 f.n = Spec.forsPkFromSig p sig md pk z.address := by
  rw [h]
  unfold roots value rootsAddr
  simp only [Spec.forsPkFromSig,Spec.T,v.family,v.width,v.a,v.k,Spec.shake256,mix,List.foldl_append,Args.address]


end Forest
end HarnessX86.Process
