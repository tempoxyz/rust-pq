import HarnessX86.FRoot
import HarnessX86.FConsume
import HarnessX86.RLengths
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

structure Trees (f : F) : Prop where
  tip : Tip f
  adv : Advance f
  fold : Fold f

theorem trees16 : Trees f16 := ⟨tip16,advance16,fold16⟩
theorem trees24 : Trees f24 := ⟨tip24,advance24,fold24⟩
theorem trees32 : Trees f32 := ⟨tip32,advance32,fold32⟩

def value (p : Spec.Params) (addr : Spec.Adrs) (pk sig : Bytes) (ds : List Nat) (i : Nat) :=
  let sk := Spec.block p sig (i*(p.a+1))
  let j := i*2^p.a+ds[i]!
  let node := Spec.F p pk {addr with word2:=0,word3:=j} sk
  let auth := (sig.drop ((i*(p.a+1)+1)*p.n)).take (p.a*p.n)
  Spec.climb p node ds[i]! j auth p.a pk addr

theorem valueEq (e : Space f z m) (prof : Profile f p z) (hi : i < z.k) :
    rootVal f p z m ds i =
      value p z.address (outBytes m z.seed f.n) (outBytes m z.sig z.len) ds i := by
  obtain ⟨t,_,sz⟩ := cut e hi
  have h := Nat.mul_le_mul_right f.n t
  rw [Nat.add_mul] at h
  have l := e.enough
  unfold F.total at l
  simp only [value,Spec.block,prof.a,prof.width,rootVal,index,leafVal,trail,offset]
  unfold offset at sz h
  rw [← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega),
    ← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega)]

theorem Trees.row (b : Trees f) (v : Env f z s.mem ptr ds) (h : AtHead f z s i)
    (pc : s.rip = BitVec.ofNat 64 f.head) (il : i < z.k) (prof : Profile f p z)
    (pos : s.mem.readLE (z.sp+f.acc+200) 8 < 136) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=z.k then f.finish else f.head)) s fun t =>
      AtHead f z t (i+1) ∧ MemFrame s.mem t.mem (rowAreas f z.sp) ∧
      t.mem.readLE (z.sp+f.acc+200) 8 < 136 ∧
      sponge t.mem (z.sp+f.acc) =
        (value p z.address (outBytes s.mem z.seed f.n) (outBytes s.mem z.sig z.len) ds i).foldl
          Spec.Keccak.feed (sponge s.mem (z.sp+f.acc)) ∧
      (value p z.address (outBytes s.mem z.seed f.n) (outBytes s.mem z.sig z.len) ds i).length = f.n := by
  have g := b.tip.path.layout
  have o := b.tip.path.places
  refine bind (b.tip.root b.adv v h pc il prof) ?_
  rintro t tp rt ⟨ct,ft,it,out⟩
  have ff : MemFrame s.mem t.mem (rowAreas f z.sp) := ft.mono (fun _ _ o => o.2)
  have vt := v.pass g o ff rt
  have state := sponge_frame ft _ (o.root z.sp).1
  rw [valueEq v.space prof il] at out
  have pos' : t.mem.readLE (z.sp+f.acc+200) 8 < 136 := by
    have hpos : t.mem.readLE (z.sp+f.acc+200) 8 = s.mem.readLE (z.sp+f.acc+200) 8 := congrArg Prod.snd state
    omega
  refine (b.fold.run g o vt.space ct tp it il vt.book.num pos').mono ?_
  rintro u ⟨hu,fu,pu,vu⟩
  exact ⟨hu,ff.trans fu (fun _ _ o => ⟨o,o⟩),pu,by rw [vu,out,state],by rw [← out,out_len]⟩

end Forest
end HarnessX86.Process
