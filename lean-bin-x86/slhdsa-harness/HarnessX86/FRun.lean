import HarnessX86.FPrepare
import HarnessX86.FEnd
import HarnessX86.FPublish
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

structure Code (f : F) : Prop where
  front : Front f
  trees : Trees f
  last : EndCode f
  send : Publish f
  ret : Return f

theorem code16 : Code f16 := ⟨front16,trees16,end16,publish16,ret16⟩
theorem code24 : Code f24 := ⟨front24,trees24,end24,publish24,ret24⟩
theorem code32 : Code f32 := ⟨front32,trees32,end32,publish32,ret32⟩

def spent (m : Memory) (off : Nat) := ∃ last, off ≤ last ∧ last ≤ off+1536 ∧ Pool m last

def initial (f : F) (z : Args) (m : Memory) := mix (outBytes m z.seed f.n ++ (rootsAddr z).bytes)

theorem Front.starting (c : Front f) (e : Inputs f z s.mem off) (pc : s.rip = BitVec.ofNat 64 f.pc)
    (w : In f z s) :
    ReachesRet image (BitVec.ofNat 64 f.head) s fun t =>
      AtHead f z t 0 ∧ (∃ ptr, Env f z t.mem ptr (digits z s.mem)) ∧
      t.mem.readLE (z.sp+f.acc+200) 8 = f.n+32 ∧
      sponge t.mem (z.sp+f.acc) = initial f z s.mem ∧
      spent t.mem off ∧ stored f z s t.mem ∧ MemFrame s.mem t.mem (stack f z.sp off) := by
  have g := c.parse.layout
  have lo := e.space.lo
  have addr := e.addr
  obtain ⟨got,baseLo,endAt⟩ := BaseB.bot
  have fr : f.frame=f.acc+264 := rfl
  refine bind (c.parse.run e pc w) ?_
  rintro t tp rt ⟨t4,t5,met,⟨q,dt,pt⟩,⟨last,lb,ub,pool⟩,st,ft⟩
  have caller : Caller f z s.mem := ⟨w.size,w.seed,w.addr⟩
  have te := e.space.stackPass ft rt
  have := dt.below
  have : cursor < 2^47 := by decide
  refine bind (c.prepare te tp t4 t5 met (caller.pass ft (by simp [stack];omega))
    (e.point.pass ft (by simp [stack];omega)) pt (by omega) addr e.addrTop
    ((ft.accessible _ _ _).trans e.addrRead)) ?_
  rintro u up ru ⟨hu,bu,fu,pos,sg⟩
  have f0 := ft.trans fu (rs'' := stack f z.sp off) (by simp [stack,work];intros;omega)
  have du := dt.pass lo fu
  rw [bytes_frame ft z.seed f.n e.seedOut] at sg
  exact ReachesRet.done up ⟨hu,⟨q,⟨e.space.stackPass f0 (ru.trans rt),bu,du.vals,du.len,du.small,
    du.below,du.rd⟩⟩,pos,sg,⟨last,lb,ub,pool.pass fu (by simp [work];omega) (by simp [work];omega)⟩,
    slots.frame st fu (by simp [work,pushes]),f0⟩

def output (f : F) (p : Spec.Params) (z : Args) (m : Memory) :=
  Spec.forsPkFromSig p (outBytes m z.sig z.len) (outBytes m z.md z.bytes) (outBytes m z.seed f.n) z.address

theorem Code.evaluate (c : Code f) (e : Inputs f z s.mem off) (pc : s.rip = BitVec.ofNat 64 f.pc)
    (w : In f z s) (prof : Profile f p z) (small : endPos f z.k < 128) (al : endPos f z.k % 8 = 0) :
    ReachesRet image (BitVec.ofNat 64 f.emit) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ t.mem.readLE (z.sp+f.d) 8 = z.d ∧
      outBytes t.mem (z.sp+f.result) f.n = output f p z s.mem ∧
      spent t.mem off ∧ stored f z s t.mem ∧ MemFrame s.mem t.mem (stack f z.sp off) := by
  have g := c.front.parse.layout
  have pl := c.front.parse.places
  have lo := e.space.lo
  obtain ⟨got,baseLo,endAt⟩ := BaseB.bot
  have fr : f.frame=f.acc+264 := rfl
  refine chain (c.front.starting e pc w) ?_
  rintro t tp ⟨ht,⟨q,v⟩,pos,init,⟨last,lb,ub,pool⟩,st,ft⟩
  refine bind (c.trees.loop v ht tp prof pos z.k (Nat.le_refl _)) ?_
  rintro u up ru ⟨hu,fu,pu,state⟩
  simp only [ite_true] at up
  have vu := v.pass g pl fu ru
  rw [bytes_frame ft z.seed f.n e.seedOut,bytes_frame ft z.sig z.len e.sigOut,init] at state
  refine (c.last.run vu.space up hu.stack vu.book.d pu small al).mono ?_
  rintro y ⟨y4,yd,fy,out⟩
  have ff := (wideRows g pl fu).trans (wide g fy) (rs'' := work f z.sp) (fun _ _ h => ⟨h,h⟩)
  refine ⟨y4,yd,out.trans (forestEq prof _ _ _ state),
    ⟨last,lb,ub,pool.pass ff (by simp [work];omega) (by simp [work];omega)⟩,
    slots.frame st ff (by simp [work,pushes]),ft.trans ff (by simp [stack,work];intros;omega)⟩

end Forest
end HarnessX86.Process
