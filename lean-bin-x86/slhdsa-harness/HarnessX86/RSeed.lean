import HarnessX86.RAddr
import HarnessX86.RCopy
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Recovery
open Janus.Arm64 (revBytesNat)
variable {r : R} {z : Args} {s t u : State} {m m1 m2 : Memory} {sp i j pos p off a n : Nat} {rs : List (Nat × Nat)}

abbrev A (r : R) : ByteLoop := ⟨r.one.head,r.one.latch,r.one.done,5,r.seedR,0,r.aa,r.n⟩
abbrev B (r : R) : ByteLoop := ⟨r.two.head,r.two.latch,r.two.done,5,4,r.bb,r.aa,32⟩
abbrev C (r : R) : ByteLoop := ⟨r.three.head,r.three.latch,r.three.done,5,4,r.x,r.bb,r.n⟩
abbrev F (r : R) : ByteLoop := ⟨r.fold.head,r.fold.latch,r.fold.done,r.jr,4,r.aa,r.acc,r.n⟩

structure Engine (r : R) : Prop where
  layout : Layout r
  live : Live r
  slots : r.be+12 ≤ r.aa ∧ r.treeBE+8 ≤ r.aa
  clear : Clear r
  one : Body (A r)
  aEnd : Latch (A r)
  emit : Serialize r
  two : Body (B r)
  bEnd : Latch (B r)
  copyAB : CopyBlock r.two.done r.copy1 r.br r.ar r.bb r.aa
  resume : Resume r
  three : Body (C r)
  cEnd : Latch (C r)
  copyBA : CopyBlock r.three.done r.copy2 r.ar r.br r.aa r.bb
  stream : Stream.Code (F r) 5 r.cross false

theorem engine16 : Engine v16 :=
  ⟨layout16,by constructor <;> decide,by decide,clear16,r16_1_body,r16_1_latch,addr16,
   r16_2_body,r16_2_latch,copyAB16,resume16,r16_3_body,r16_3_latch,copyBA16,r16_4_stream⟩

theorem engine24 : Engine v24 :=
  ⟨layout24,by constructor <;> decide,by decide,clear24,r24_1_body,r24_1_latch,addr24,
   r24_2_body,r24_2_latch,copyAB24,resume24,r24_3_body,r24_3_latch,copyBA24,r24_4_stream⟩

theorem engine32 : Engine v32 :=
  ⟨layout32,by constructor <;> decide,by decide,clear32,r32_1_body,r32_1_latch,addr32,
   r32_2_body,r32_2_latch,copyAB32,resume32,r32_3_body,r32_3_latch,copyBA32,r32_4_stream⟩

theorem Engine.begin (h : Engine r) (e : Space r z s.mem) (c : Core r z s i)
    (pc : s.rip = BitVec.ofNat 64 r.body) :
    ReachesRet image (BitVec.ofNat 64 r.one.done) s fun t =>
      stable s t ∧ t.regs 0 = BitVec.ofNat 64 r.n ∧ MemFrame s.mem t.mem [(z.sp+r.aa,z.sp+r.aa+208)] ∧
      sponge t.mem (z.sp+r.aa) =
        (outBytes s.mem z.seed r.n).foldl Spec.Keccak.feed Spec.Keccak.initial ∧
      t.mem.readLE (z.sp+r.aa+200) 8 = r.n := by
  have l := h.layout
  have u := l.between
  have b := l.above
  have size := l.size
  have lb := l.positive
  have top := e.hi
  have lo := e.lo
  have reg := h.live.seed.1
  simp at reg
  have fr : r.frame = r.acc+264 := rfl
  refine chain (h.clear s z.sp pc c.stack e.align (by omega) (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨kt,t0,t5,mt⟩
  rw [zeroBlocks_ok] at mt
  have f : MemFrame s.mem t.mem [(z.sp+r.aa,z.sp+r.aa+208)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
  have ct := c.pass h.live kt
  have sep : z.sp+r.aa+208 ≤ z.seed ∨ z.seed+r.n ≤ z.sp+r.aa := by
    have := e.seedApart;unfold R.frame at this;omega
  have init : sponge t.mem (z.sp+r.aa) = Spec.Keccak.initial := by rw [mt];exact init_sponge ..
  have p : t.mem.readLE (z.sp+r.aa+200) 8 = 0 := congrArg Prod.snd init
  refine (shortLoop (A r) h.one h.aEnd (by change 5 ≠ 4;decide) (by change 3 ≤ r.seedR;omega)
    (by change r.seedR ≠ 5;omega) lb t z.sp z.seed 0 tp ct.stack ct.seed t5 t0
    (by change 0+r.n < 136;omega) (by change z.sp+r.aa+208 ≤ _;omega) e.seedTop sep
    (by rw [f.accessible];exact e.wr (by omega) (by change z.sp+r.aa+208 ≤ _;unfold R.frame;omega))
    (by rw [f.accessible];exact e.seed) p).mono ?_
  rintro u ⟨u0,_,ku,fu,pu,eu⟩
  simp only [Nat.add_zero,Nat.zero_add] at u0 ku fu pu eu
  rw [init,bytes_frame f _ _ (by simp;omega)] at eu
  exact ⟨kt.trans (stable.held ku),u0,f.trans fu (fun _ _ h => ⟨h,h⟩),eu,pu⟩

theorem Fields.pass (h : Fields r z m i) (f : MemFrame m m1 rs)
    (p : Outside (z.sp+r.be) 12 rs) (q : Outside (z.sp+r.treeBE) 8 rs) : Fields r z m1 i :=
  ⟨⟨(f.readLE _ _ (p.of_sub (by omega) (by omega))).trans h.layer,(f.readLE _ _ q).trans h.tree,
    (f.readLE _ _ (p.of_sub (by omega) (by omega))).trans h.node⟩,
    (f.readLE _ _ (p.of_sub (by omega) (by omega))).trans h.chain⟩

end Recovery
end HarnessX86.Process
