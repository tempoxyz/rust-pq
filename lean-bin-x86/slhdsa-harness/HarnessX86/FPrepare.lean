import HarnessX86.FBook
import HarnessX86.FParse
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

structure Front (f : F) : Prop where
  parse : Parse f
  load : ToSeed f
  seed : SeedCorrect f.hash.seed f.n
  start : Begin f
  setup : SetupOK f
  book : BookOK f
  prior : f.d+8 ≤ f.acc ∧ f.sig+8 ≤ f.acc ∧ f.len+8 ≤ f.acc ∧ f.num+8 ≤ f.acc ∧
    f.dp+8 ≤ f.acc ∧ f.tree+8 ≤ f.acc

theorem front16 : Front f16 :=
  ⟨parse16,toSeed16,start16_correct,begin16,setup16,book16,by decide⟩
theorem front24 : Front f24 :=
  ⟨parse24,toSeed24,start24_correct,begin24,setup24,book24,by decide⟩
theorem front32 : Front f32 :=
  ⟨parse32,toSeed32,start32_correct,begin32,setup32,book32,by decide⟩

theorem Setup.pass (d : Setup f z m ptr) (c : Front f)
    (b : MemFrame m m1 [(z.sp-296,z.sp),(z.sp+f.acc,z.sp+f.acc+208)]) :
    Setup f z m1 ptr := by
  have g := c.parse.layout
  have := g.low
  have := g.between
  have := g.above
  have := c.prior
  refine ⟨⟨(b.readLE _ _ ?_).trans d.dst,(b.readLE _ _ ?_).trans d.sig,(b.readLE _ _ ?_).trans d.len,
    (b.readLE _ _ ?_).trans d.num,(b.readLE _ _ ?_).trans d.small,(b.readLE _ _ ?_).trans d.a⟩,
    (b.readLE _ _ ?_).trans d.ptr,(b.readLE _ _ ?_).trans d.layer,(b.readLE _ _ ?_).trans d.tree,
    (b.readLE _ _ ?_).trans d.kp⟩ <;> simp <;> omega

theorem Front.prepare (c : Front f) (e : Space f z s.mem) (pc : s.rip = BitVec.ofNat 64 f.b2.done)
    (h4 : s.regs 4 = BitVec.ofNat 64 z.sp) (h5 : s.regs 5 = BitVec.ofNat 64 z.a)
    (v : Meta f z s.mem) (r : Caller f z s.mem) (x : Point z s.mem)
    (hptr : s.mem.readLE (z.sp+f.aa+8) 8 = ptr) (ph : ptr < 2^47)
    (sep : z.sp+f.frame+24 ≤ z.ad) (top : z.ad+20 ≤ 2^47) (rd : s.mem.accessible z.ad 20 false) :
    ReachesRet image (BitVec.ofNat 64 f.head) s fun t =>
      AtHead f z t 0 ∧ Book f z t.mem ptr ∧ MemFrame s.mem t.mem (work f z.sp) ∧
      t.mem.readLE (z.sp+f.acc+200) 8 = f.n+32 ∧
      sponge t.mem (z.sp+f.acc) = mix (outBytes s.mem z.seed f.n ++ (rootsAddr z).bytes) := by
  have g := c.parse.layout
  have lo := e.lo
  have hi := e.hi
  have := g.above
  have := g.between
  have := e.seedAway
  have bot : 0x230000 ≤ bssEnd := by decide
  have fr : f.frame=f.acc+264 := rfl
  refine bind (c.load s z ptr pc h4 h5 v r x hptr (by omega) hi sep top e.k.2 e.tree e.layer e.kp
    (e.wr (by omega) (by omega)) rd) ?_
  rintro t tp rt ⟨reg,t4,t7,t6,t2,mt⟩
  have st := c.setup z s.mem ptr v lo ph e.layer e.tree e.kp
  rw [← mt] at st
  obtain ⟨ft,k,ra,ad⟩ := st
  have te := e.worked ft rt
  refine bind (c.seed t z.sp (z.sp+f.acc) z.seed (z.sp+f.aa) f.seeded tp t4 t7 t6 t2 ra g.seedPc
    (by omega) (by omega) e.align (by omega) (by omega) e.seedTop (by omega) (by omega) (by omega)
    (te.wr (by omega) (by omega)) (te.wr (by omega) (by omega)) te.seed
    (te.rd (by omega) (by omega)) te.const.copy) ?_
  rintro u up ru ⟨u4,su,fu,pos,out⟩
  have f0 := ft.trans fu (rs'' := work f z.sp) (by simp [work];intros;omega)
  have ku := k.pass c fu
  have xu := x.pass f0 (by simp [work];omega)
  refine (c.start u z ptr up u4 (reg.pass su) ku xu.typ e.k.1 e.k.2 e.a.2 sep top
    ((f0.accessible _ _ _).trans (e.wr (by omega) (by omega))) ((f0.accessible _ _ _).trans rd)).mono ?_
  rintro w ⟨cw,mw⟩
  obtain ⟨fw,dw⟩ := c.book z u.mem ptr ku e.a.2
  rw [← mw] at fw dw
  refine ⟨cw,dw,f0.trans fw (by simp [work];intros;omega),(fw.readLE _ _ (by simp)).trans pos,?_⟩
  rw [sponge_frame fw _ (by simp),out,ad,bytes_frame ft _ _ (by simp [work];omega)]

end Forest
end HarnessX86.Process
