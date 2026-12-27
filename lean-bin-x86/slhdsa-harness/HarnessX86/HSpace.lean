import HarnessX86.HEnter
import HarnessX86.HStream
import HarnessX86.StreamRun
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

structure Front (z : H) : Prop where
  small : 0 < z.n ∧ z.n ≤ 32
  entry : Enter z
  r1 : Body z.rnd
  r2 : Latch z.rnd
  key : NextKey z
  k1 : Body z.pk
  k2 : Latch z.pk
  rt : NextRoot z
  t1 : Body z.root
  t2 : Latch z.root
  msg : NextMsg z
  stream : ∀ len, Stream.Code (z.msg len) 14 (z.pc+0x23f) true

theorem front16 : Front h16 :=
  ⟨by decide,enter16,rnd16body,rnd16latch,key16,pk16body,pk16latch,root16,root16body,root16latch,
   loop16,msg16⟩

theorem front24 : Front h24 :=
  ⟨by decide,enter24,rnd24body,rnd24latch,key24,pk24body,pk24latch,root24,root24body,root24latch,
   loop24,msg24⟩

theorem front32 : Front h32 :=
  ⟨by decide,enter32,rnd32body,rnd32latch,key32,pk32body,pk32latch,root32,root32body,root32latch,
   loop32,msg32⟩

structure Slice (m : Memory) (sp a len : Nat) : Prop where
  top : a+len ≤ 2^47
  apart : a+len ≤ sp-296 ∨ sp+496 ≤ a
  read : m.accessible a len false

def frame (sp : Nat) := [(sp-296,sp+488)]

theorem Slice.outside (h : Slice m sp a len) : Outside a len (frame sp) := by
  have := h.apart
  simp [frame];omega

theorem Slice.pass (h : Slice m sp a len) {rs} (f : MemFrame m m1 rs) :
    Slice m1 sp a len := ⟨h.top,h.apart,(f.accessible _ _ _).trans h.read⟩

structure Space (m : Memory) (sp : Nat) : Prop where
  lo : bssEnd+296 ≤ sp
  hi : sp+504 ≤ 2^47
  al : sp%16 = 0
  stack : m.accessible (sp-296) 800 true

theorem Space.wr (e : Space m sp) (lo : sp-296 ≤ a) (hi : a+n ≤ sp+504) :
    m.accessible a n true := accessible_mono _ e.stack lo (by have := e.lo;omega)

theorem Space.pass (e : Space m sp) {rs} (f : MemFrame m m1 rs) : Space m1 sp :=
  ⟨e.lo,e.hi,e.al,(f.accessible _ _ _).trans e.stack⟩

theorem startOK (s : State) (sp d n : Nat) (hd : d < 2^47) (hn : n < 2^47)
    (mt : t.mem = zeroBlocks (opening s sp d n) (sp+16) 13) :
    MemFrame s.mem t.mem (frame sp) ∧ slots s t.mem (sp+440) pushes ∧
    t.mem.readLE sp 8 = d ∧ t.mem.readLE (sp+8) 8 = n ∧ sponge t.mem (sp+16) = Spec.Keccak.initial ∧
    t.mem.readLE (sp+16+200) 8 = 0 := by
  rw [zeroBlocks_ok] at mt
  have f : MemFrame (spill s (sp+440) pushes) t.mem [(sp,sp+224)] := by
    rw [mt];unfold opening
    repeat' first | apply MemFrame.refl | refine memFrame_write_in ?_ _ _ _ (by simp;intros;omega)
  have ft := (spill_frame s (sp+440) pushes).trans f (rs'' := frame sp)
    (by simp [frame,pushes];intros;omega)
  refine ⟨ft,(spill_ok _ _ _).frame f (by simp [pushes]),?_,?_,by rw [mt];exact init_sponge ..,?_⟩
  · rw [mt];unfold opening;rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [mt];unfold opening
    rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [mt,Janus.Arm64.Memory.readLE_writeLE_inside _ _ (by omega) (by omega),Nat.zero_div,Nat.zero_mod]

end HMsg
end HarnessX86.Process
