import HarnessX86.ZLast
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

structure Entry (v : Z) (s : State) (sp par out a len : Nat) : Prop where
  stack : s.regs 4=BitVec.ofNat 64 (sp+v.s.frame-8)
  dest : s.regs 7=BitVec.ofNat 64 out
  params : s.regs 6=BitVec.ofNat 64 par
  data : s.regs 2=BitVec.ofNat 64 a
  size : s.regs 1=BitVec.ofNat 64 len

structure Room (v : Z) (sp out ra : Nat) (m : Memory) : Prop where
  space : SignF.Space v.s sp m
  low : sp+v.s.frame≤out
  high : out+24≤2^47
  stack : m.accessible (sp-4096) (4096+v.s.frame) true
  slot : m.accessible out 24 true
  input : m.accessible inputBase inputSize false
  back : m.readLE (sp+v.s.frame-8) 8=ra
  small : ra<2^47

theorem Room.trailer (e : Room v sp out ra s.mem) (f : MemFrame s.mem m (openArea v sp))
    (sl : slots s m (sp+v.s.save) Serialize.pushes) :
    SignHT.Trailer v.h sp out ra s m := by
  have := e.space.lo
  have large := e.stack
  unfold Z.s at large
  exact ⟨e.space.lo,e.space.al,e.low,e.high,
    (f.accessible _ _ _).trans (accessible_mono _ large (by omega) (by omega)),
    (f.accessible _ _ _).trans e.slot,sl,(f.readLE _ _ (by simp [openArea,SignF.S.frame,Z.s];omega)).trans e.back,
    e.small⟩

theorem Room.prfInput (e : Room v sp out ra m) (l : Layout v) : m.accessible v.nonce v.n false := by
  have b := l.input
  unfold bssEnd at b
  unfold Z.nonce
  exact accessible_mono _ e.input (by unfold Verify.seed;omega) (by omega)

theorem openMore (f : MemFrame m m1 (rateAreas sp v.acc))
    (b : MemFrame m1 m2 (lower v sp)) : MemFrame m m2 (lower v sp) :=
  f.trans b (by simp [lower,area,rateAreas];intros;omega)

theorem contained (l : Layout v) (f : MemFrame m m1 (lower v sp)) :
    MemFrame m m1 [(sp-4096,sp+v.s.save)] := by
  have := l.aa
  have := l.stack
  have := l.key
  exact f.mono (by simp [lower,area];intros;omega)

theorem remains (b : Back v) (sp : Nat) :
    Outside (sp+v.s.par) 8 (lower v sp) ∧ Outside (sp+v.s.sk) v.n (lower v sp) := by
  obtain ⟨_,_,hp,hs,_⟩ := b.gaps.stable sp
  have := b.gaps.par
  exact ⟨⟨by omega,hp⟩,⟨by have := b.skOut;omega,hs⟩⟩

end PrfMsg
end HarnessX86.Process
