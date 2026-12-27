import HarnessX86.MHPlace
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def startMem (q : Config) (z : Args) (s : State) :=
  let m := spill s (z.sp+q.save) Mgf.pushes
  let m := m.writeLE (z.sp+q.rootAt) 8 z.rt
  let m := m.writeLE (z.sp+q.mAt) 8 z.want
  m.writeLE (z.sp+q.ds) 8 z.d

def Entry (q : Config) :=
  ∀ (s : State) (z : Args), s.rip=BitVec.ofNat 64 q.entry →
    s.regs 4=BitVec.ofNat 64 (z.sp+(q.frame-8)) → initialRegs z s →
    s.mem.readLE (z.sp+q.frame) 8=z.len → z.sp+q.frame+8≤2^47 → 8≤z.sp →
    s.mem.accessible (z.sp-8) (8+q.frame+8) true →
    ReachesRet image 0x208a00 s fun t =>
      armed q z false t ∧ Scratch.request t z.sp z.sp 0 q.n ∧
      t.mem=(Scratch.vacant (startMem q z s) z.sp).writeLE (z.sp-8) 8 q.init

local macro "mh_entry " q:term : tactic => `(tactic| (
  rintro s z pc h4 ⟨h7,h6,h2,h1,h8,h9⟩ l hi lo hw
  simp [$q:term] at pc h4 l hi hw
  janus64_run until [0x208a00]
  all_goals
    simp [armed,first,Scratch.request,Method.args,$q:term,setRegF]
    all_goals repeat' first | rfl | apply And.intro | bv_omega))

theorem entry16 : Entry c16 := by mh_entry c16
theorem entry24 : Entry c24 := by mh_entry c24
theorem entry32 : Entry c32 := by mh_entry c32
theorem entry (h : Real q) : Entry q := by
  rcases h with rfl|rfl|rfl
  · exact entry16
  · exact entry24
  · exact entry32

structure Book (q : Config) (z : Args) (s : State) (m : Memory) : Prop where
  slots0 : slots s m (z.sp+q.save) Mgf.pushes
  root : m.readLE (z.sp+q.rootAt) 8=z.rt
  want : m.readLE (z.sp+q.mAt) 8=z.want
  dst : m.readLE (z.sp+q.ds) 8=z.d
  ra : m.readLE (z.sp+q.frame-8) 8=s.mem.readLE (z.sp+q.frame-8) 8

theorem Book.pass (h : Book q z s m) (l : Layout q) (e : Env q z m)
    (f : MemFrame m m1 (localArea q z)) : Book q z s m1 := by
  have lo := e.space.low
  have ce := Buffer.floor.2.1
  obtain ⟨_,_,fr,r,w,d,lb,dg,_⟩ := l
  refine ⟨h.slots0.frame f ?_,(f.readLE _ _ ?_).trans h.root,(f.readLE _ _ ?_).trans h.want,
    (f.readLE _ _ ?_).trans h.dst,(f.readLE _ _ ?_).trans h.ra⟩ <;>
    simp [Mgf.pushes,localArea] <;> omega

theorem startFacts (h : Real q) (e : Env q z s.mem) :
    MemFrame s.mem (startMem q z s) [(z.sp,z.sp+q.frame-8)] ∧ Book q z s (startMem q z s) := by
  have a := e.root.hi
  have c := e.want
  have d := e.end0
  have l := h.layout
  have lo := l.low
  have fr := l.frame
  have dims := l.dig
  have u := l.root
  have w := l.m
  have k := l.d
  have f : MemFrame (spill s (z.sp+q.save) Mgf.pushes) (startMem q z s) [(z.sp+24,z.sp+q.buf)] := by
    unfold startMem
    iterate 3 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  have all := (spill_frame s (z.sp+q.save) Mgf.pushes).trans f (rs'':=[(z.sp,z.sp+q.frame-8)])
    (by simp [Mgf.pushes];intros;omega)
  refine ⟨all,(spill_ok _ _ _).frame f (by simp [Mgf.pushes];omega),?_,?_,?_,all.readLE _ _ (by simp)⟩
  all_goals
    rcases h with rfl|rfl|rfl <;>
      simp (disch:=omega) only [startMem,c16,c24,c32,readLE_writeLE_disjoint,readLE_writeLE_self,
        Nat.mod_eq_of_lt (show z.rt<256^8 by omega),Nat.mod_eq_of_lt (show z.want<256^8 by omega),
        Nat.mod_eq_of_lt (show z.d<256^8 by omega)]


end Sha.Message
end HarnessX86.Process
