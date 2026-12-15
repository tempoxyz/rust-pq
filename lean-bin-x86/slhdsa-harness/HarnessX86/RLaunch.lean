import HarnessX86.RPrologue
import HarnessX86.RHoist
import HarnessX86.SeedProof
import HarnessX86.RConsume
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

open Arena

structure Front (r : R) : Prop where
  start : Start r
  geo : Distinct r
  seed : ToSeed r
  run : SeedCorrect r.tree.seed r.n
  init : Begin r
  ok : HoistOK r
  loop : Body r

theorem front16 : Front v16 :=
  ⟨⟨entry16,before16,Digits.code16,distinct16.sig⟩,distinct16,seed16,start16_correct,begin16,hoist16,body16⟩
theorem front24 : Front v24 :=
  ⟨⟨entry24,before24,Digits.code24,distinct24.sig⟩,distinct24,seed24,start24_correct,begin24,hoist24,body24⟩
theorem front32 : Front v32 :=
  ⟨⟨entry32,before32,Digits.code32,distinct32.sig⟩,distinct32,seed32,start32_correct,begin32,hoist32,body32⟩

theorem Front.absorb (c : Front r) (e : Space r z s.mem)
    (pc : s.rip = BitVec.ofNat 64 r.digit) (h4 : s.regs 4 = BitVec.ofNat 64 z.sp)
    (h : Early r z s) (b : Book r z s.mem) (j : Pts r z s.mem) (d : ListAt r z s.mem ptr ds) :
    ReachesRet image (BitVec.ofNat 64 r.seeded) s fun t =>
      t.regs 4 = BitVec.ofNat 64 z.sp ∧ Early r z t ∧ Book r z t.mem ∧ Pts r z t.mem ∧
      ListAt r z t.mem ptr ds ∧ t.mem.readLE (z.sp+r.kp) 4 = z.kp ∧
      MemFrame s.mem t.mem (stackPart r z.sp) ∧ t.mem.readLE (z.sp+r.acc+200) 8 = r.n+32 ∧
      sponge t.mem (z.sp+r.acc) = mix (outBytes s.mem z.seed r.n ++ (Spec.wotsPkAdrs z.address).bytes) := by
  have l := c.loop.layout
  have k := c.loop.protectedSlots
  have lo := e.lo
  have hi := e.hi
  have sep := e.seedApart
  have low := k.low
  have ab := l.above
  have g := l.between
  have hvec : r.vec=r.bb-24 := rfl
  have free := l.free
  have fr : r.frame = r.acc+264 := rfl
  have bot : 0x230000 ≤ bssEnd := by decide
  refine chain (c.seed s z pc h4 h (by omega) (by omega) (e.wr (by omega) (by omega))
    e.kp e.layer e.tree) ?_
  rintro t tp ⟨t4,t7,t6,t2,st,mt⟩
  obtain ⟨ft,ra,kp,addr⟩ := buildOK l k e mt
  have rk := (bytes_frame ft z.seed r.n (by simp;omega))
  refine (c.run t z.sp (z.sp+r.acc) z.seed (z.sp+r.aa) r.seeded tp t4 t7 t6 t2 ra l.seeded
    (by omega) (by omega) e.align (by omega) (by omega) e.seedTop (by omega) (by omega) (by omega)
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega)))
    ((ft.accessible _ _ _).trans (e.wr (by omega) (by omega))) ((ft.accessible _ _ _).trans e.seed)
    ((ft.accessible _ _ _).trans (e.rd (by omega) (by omega))) (e.const.copy.frame ft (by simp;omega))).mono ?_
  rintro u ⟨u4,su,fu,pos,out⟩
  rw [addr,rk] at out
  have f := ft.trans fu (rs'' := beforeSeed r z.sp) (by simp [beforeSeed];intros;omega)
  have ff : MemFrame s.mem u.mem (stackPart r z.sp) :=
    f.mono (by simp [stackPart,beforeSeed];intros;omega)
  obtain ⟨o1,o2,o3,o4⟩ := c.geo.book z.sp
  refine ⟨u4,h.pass (st.trans su) c.geo.sig,b.pass f o1 o2 o3 o4,j.pass ff (by simp [stackPart];omega),
    ⟨d.toDigData.pass lo ff,(f.readLE _ _ ?_).trans d.pointer,(f.readLE _ _ ?_).trans d.len⟩,
    (fu.readLE _ _ ?_).trans kp,ff,pos,out⟩ <;> simp [beforeSeed] <;> omega

end Recovery
end HarnessX86.Process
