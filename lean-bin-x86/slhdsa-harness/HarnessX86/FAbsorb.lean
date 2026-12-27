import HarnessX86.FFeed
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

def transcript (f : F) (l : Lane) (z : Args) (h j : Nat) (m : Memory) :=
  preimage f z h j m ++ (outBytes m (z.sp+l.src) f.n ++ outBytes m (z.sp+l.dst) f.n)

theorem Engine.absorb (b : Engine f l) (e : Space f z s.mem)
    (c : Core f z s) (pc : s.rip = BitVec.ofNat 64 l.one.head)
    (r0 : s.regs 0 = 0) (r15 : s.regs 15 = 0) (r14 : s.regs 14 = BitVec.ofNat 64 j)
    (init : sponge s.mem (z.sp+f.aa) = Spec.Keccak.initial)
    (d : Fields f z s.mem h) (hh : h < 2^32) (hj : j < 2^32) :
    ReachesRet image (BitVec.ofNat 64 l.second) s fun t =>
      Stream.Keep 15 s t ∧ MemFrame s.mem t.mem (block f z.sp) ∧
      sponge t.mem (z.sp+f.aa) = mix (transcript f l z h j s.mem) ∧
      t.mem.readLE (z.sp+f.aa+200) 8 = f.n+32+f.n+f.n := by
  have g := b.layout
  have fr : f.frame=f.acc+264 := rfl
  have := g.above
  have := g.between
  refine bind (b.prepared e c pc r0 r15 r14 init d hh hj) ?_
  rintro t tp rt ⟨kt,ft,vt,pt⟩
  have et := e.lane g ft rt
  have ct := c.pass g kt (Or.inr rfl)
  refine bind (b.join et ct tp pt) ?_
  rintro u up ru ⟨ku,fu,vu,pu⟩
  have eu := et.lane g fu ru
  have cu := ct.pass g ku (Or.inr rfl)
  refine (clone b.ba eu up cu.stack cu.ar cu.br b.second (by omega) (by omega) (by omega)).mono ?_
  rintro w ⟨kw,fw,vw⟩
  have f1 := ft.trans fu (rs'' := block f z.sp) (fun _ _ o => ⟨o,o⟩)
  refine ⟨(kt.trans ku).trans kw,f1.trans fw (by simp [block];intros;omega),?_,(congrArg Prod.snd vw).trans pu⟩
  rw [vw,vu,vt,bytes_frame ft _ _ (outside g b.src).1,bytes_frame ft _ _ (outside g b.dst).1]
  simp only [transcript,mix,List.foldl_append]

end Forest
end HarnessX86.Process
