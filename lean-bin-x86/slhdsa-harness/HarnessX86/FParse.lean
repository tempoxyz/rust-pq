import HarnessX86.FInputs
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

structure Parse (f : F) : Prop where
  layout : Layout f
  places : Places f
  enter : Enter f
  before : Before f
  code : BaseB.Code f.b2
  width : f.b2.hasWidth = true ∧ f.b2.width = 5

theorem parse16 : Parse f16 :=
  ⟨layout16,places16,enter16,before16,BaseB.codeRec16,by decide⟩
theorem parse24 : Parse f24 :=
  ⟨layout24,places24,enter24,before24,BaseB.codeRec24,by decide⟩
theorem parse32 : Parse f32 :=
  ⟨layout32,places32,enter32,before32,BaseB.codeRec32,by decide⟩

def digits (z : Args) (m : Memory) := Spec.base2b (outBytes m z.md z.bytes) z.a z.k
def stored (f : F) (z : Args) (s : State) (m : Memory) := slots s m (z.sp+f.acc+208) pushes

theorem Parse.run (b : Parse f) (e : Inputs f z s.mem off) (pc : s.rip = BitVec.ofNat 64 f.pc)
    (w : In f z s) :
    ReachesRet image (BitVec.ofNat 64 f.b2.done) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ t.regs 5 = BitVec.ofNat 64 z.a ∧ Meta f z t.mem ∧
      (∃ ptr, Data f z t.mem ptr (digits z s.mem) ∧ t.mem.readLE (z.sp+f.aa+8) 8 = ptr) ∧
      (∃ last, off ≤ last ∧ last ≤ off+1536 ∧ Pool t.mem last) ∧
      stored f z s t.mem ∧ MemFrame s.mem t.mem (stack f z.sp off) := by
  have g := b.layout
  have v := e.space
  have lo := v.lo
  have hi := v.hi
  have endAt := g.b2entry
  have := e.high
  have := v.sigTop
  have := v.enough
  have := g.positive
  have := g.between
  have := g.above
  have := g.low
  have := v.a
  have := v.k
  have dig := e.digest
  have ln := e.bytes
  have bud := e.budget
  have := BaseB.bot.2.2
  have := BaseB.bot.1
  have := BaseB.bot.2.1
  have bc : Arena.base+limit=cursor := rfl
  have fr : f.frame=f.acc+264 := rfl
  have non : 0 < z.len := by
    have := Nat.mul_pos (Nat.mul_pos v.k.1 (Nat.succ_pos z.a)) g.positive
    exact Nat.lt_of_lt_of_le this v.enough
  refine chain (b.enter s z pc w hi (v.wr (by omega) (by omega)) (by omega) (by omega)
    e.len v.a.1 v.a.2 v.k.1 v.k.2) ?_
  rintro t tp ⟨head,mt⟩
  have t0 := b.before s z w (by omega) (by omega) e.len v.a.2 v.k.2
  rw [← mt] at t0
  obtain ⟨ft,st,book,spilled,cap,ptr,len⟩ := t0
  have init : BaseB.Initial f.b2 z.bits t :=
    ⟨tp,head,by rw [g.base];exact cap,by rw [g.base];exact ptr,by rw [g.base];exact len⟩
  have live : BaseB.Live f.b2 z.bits t.mem (outBytes s.mem z.md z.bytes) off off := by
    refine ⟨⟨⟨v.a,v.k,e.bits,e.highMD⟩,?_,spilled,?_,?_,(ft.accessible _ _ _).trans e.read,
      bytes_frame ft _ _ ?_⟩,?_,?_,e.pool.pass ft (by simp;omega) (by simp;omega),?_⟩
    all_goals simp only [Args.bits,g.base]
    all_goals first | exact (ft.accessible _ _ _).trans (v.wr (by omega) (by omega)) | (simp;omega) | omega
  refine (b.code.correct live e.budget init).mono ?_
  rintro u ⟨⟨q,k,last,⟨j,bits,x,regs,vr⟩,vec,eq,lim⟩,fu⟩
  change MemFrame t.mem u.mem (BaseB.area f.b2 z.sp off) at fu
  unfold BaseB.area at fu
  rw [g.base] at fu
  have fu' : MemFrame t.mem u.mem (freed f z.sp off) := fu
  have wt := vec.vec
  change Words u.mem (z.sp+f.b2.d) q k last (digits z s.mem) at wt
  rw [g.base] at wt
  have dl : (digits z s.mem).length = z.k := BaseB.digitsLen _ _ _
  have fit := wt.fits
  have pb := wt.right eq.pool (by omega)
  have w5 := vr b.width.1
  rw [b.width.2] at w5
  refine ⟨regs.stack,w5,book.pass g b.places lo fu',⟨q,⟨wt.values,dl,BaseB.digitsBound _ _ _,
    by omega,eq.pool.rd pb.1 (by omega)⟩,wt.pointer⟩,
    ⟨last,vec.reserve.lo,lim,eq.pool⟩,st.frame fu' ?_,ft.trans fu' ?_⟩
  · simp [pushes,freed];omega
  · simp [stack,freed];intros;omega

end Forest
end HarnessX86.Process
