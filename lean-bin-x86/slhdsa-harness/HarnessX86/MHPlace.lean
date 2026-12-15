import HarnessX86.MHConfig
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

def place (q : Config) (m : Memory) (d a : Nat) :=
  let m' := if q.n=16 then m else if q.n=24 then
    m.writeLE (d+16) 8 (m.readLE (a+16) 8)
    else m.writeLE (d+16) 16 (m.readLE (a+16) 16)
  m'.writeLE d 16 (m.readLE a 16)

theorem place_ok (h : Real q) (m : Memory) (d a : Nat) :
    MemFrame m (place q m d a) [(d,d+q.n)] ∧ outBytes (place q m d a) d q.n=outBytes m a q.n := by
  rcases h with rfl|rfl|rfl <;> simp [place,c16,c24,c32]
  · exact ⟨memFrame_writeLE' ..,by rw [out_store,out_read]⟩
  · constructor
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    rw [out_join _ _ 16 8,out_join m a 16 8]
    simp (disch:=omega) only [out_stable,out_store,out_read]
  · constructor
    · iterate 2 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
      exact MemFrame.refl _ _
    rw [out_join _ _ 16 16,out_join m a 16 16]
    simp (disch:=omega) only [out_stable,out_store,out_read]

def insert (q : Config) (m : Memory) (sp ptr used a : Nat) :=
  Mgf.mark (place q m (ptr+used) a) sp (used+q.n)

theorem insert_ok (h : Real q) (e : Env q z m) (p : Pool m off) (v : Vec m d ptr cap off xs)
    (sz : xs.length=used) (hp : Source q z m a q.n ys) (ue : used+q.n≤cap)
    (lo : z.sp≤d) (hi : d+24≤z.sp+q.frame) :
    let t := insert q m d ptr used a
    MemFrame m t [(d+16,d+24),(ptr+used,ptr+used+q.n)] ∧ Pool t off ∧ Vec t d ptr cap off (xs++ys) := by
  intro t
  have low := e.space.low
  have mn := h.layout.min
  obtain ⟨vl,_,vu⟩ := v.right p (by omega)
  obtain ⟨bot,ce,_,_⟩ := Buffer.floor
  obtain ⟨f,b⟩ := place_ok h m (ptr+used) a
  have ev := e.space.pass f (by simp;omega)
  have vv := v.frame f (by simp;omega) (by simp;omega)
  have hval := vv.value
  rw [sz] at hval
  obtain ⟨g,pt,vt⟩ := Mgf.completed ev (p.pass f (by simp;omega) (by simp;omega)) lo (by omega) vv
    (by omega) (xs:=xs++ys) (len:=used+q.n) (by rw [out_join,hval,b,hp.val])
    (by rw [List.length_append,sz,hp.length]) ue
  exact ⟨f.trans g (by simp;intros;omega),pt,vt⟩

def first (_q : Config) (z : Args) (s : State) :=
  s.regs 3=BitVec.ofNat 64 z.a ∧ s.regs 14=BitVec.ofNat 64 z.pub ∧
  s.regs 5=BitVec.ofNat 64 z.pm ∧ s.regs 13=BitVec.ofNat 64 z.len

def outerRegs (q : Config) (z : Args) (s : State) :=
  s.regs 12=BitVec.ofNat 64 (z.buf q) ∧ s.regs 15=BitVec.ofNat 64 (2*q.n)

def across (q : Config) (z : Args) (inner : Bool) (s : State) :=
  s.regs 14=BitVec.ofNat 64 z.pub ∧ s.regs 5=BitVec.ofNat 64 z.pm ∧
  s.regs 13=BitVec.ofNat 64 z.len ∧ (if inner then outerRegs q z s else s.regs 3=BitVec.ofNat 64 z.a)

theorem first.pass (r : first q z s) (g : saved s t) : first q z t :=
  ⟨g.r3.trans r.1,g.r14.trans r.2.1,g.r5.trans r.2.2.1,g.r13.trans r.2.2.2⟩

theorem outerRegs.pass (r : outerRegs q z s) (g : saved s t) : outerRegs q z t :=
  ⟨g.r12.trans r.1,g.r15.trans r.2⟩

theorem across.pass (r : across q z inner s) (g : saved s t) : across q z inner t := by
  refine ⟨g.r14.trans r.1,g.r5.trans r.2.1,g.r13.trans r.2.2.1,?_⟩
  cases inner
  · exact g.r3.trans r.2.2.2
  · exact outerRegs.pass r.2.2.2 g

def armed (q : Config) (z : Args) (inner : Bool) (s : State) :=
  first q z s ∧ (inner=true → outerRegs q z s)

theorem armed.pass (r : armed q z inner s) (g : saved s t) : armed q z inner t :=
  ⟨r.1.pass g,fun a => (r.2 a).pass g⟩


end Sha.Message
end HarnessX86.Process
