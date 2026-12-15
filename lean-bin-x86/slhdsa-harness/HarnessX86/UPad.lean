import HarnessX86.UFront
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def Format.lastBits (w : Format) := if w.q.n=16 then 0x3014 else if w.q.n=24 then 0xf02a else 0xb047

def padded (w : Format) (m : Memory) (sp : Nat) :=
  (m.writeLE (sp+w.r+w.data) 1 128).writeLE (sp+w.buf+(w.total-2)) 2 w.lastBits

def trailer (w : Format) := if w.q.n=16 then Digest.D32.trailer (64+(22+w.data))
  else Digest.D64.trailer (128+(22+w.data))

theorem tail (h : Real w) : leBytes 128 1 ++ List.replicate w.gap 0#8 ++
    leBytes w.lastBits 2 = trailer w := by
  rcases h with rfl|rfl|rfl <;> decide +kernel

def text (w : Format) (ad : Spec.Adrs) (msg : Bytes) := ad.compress ++ msg ++ trailer w

theorem pad_out (h : Real w) (m : Memory) (sp : Nat)
    (a : outBytes m (sp+w.buf) 22=ad.compress)
    (d : outBytes m (sp+w.r) w.data=msg)
    (g : outBytes m (w.gapAt sp) w.gap=List.replicate w.gap 0#8) :
    MemFrame m (padded w m sp) [(sp+w.r+w.data,sp+w.buf+w.total)] ∧
    outBytes (padded w m sp) (sp+w.buf) w.total=text w ad msg := by
  have l := (layout h).endEq
  have r : w.r=w.buf+22 := rfl
  unfold padded
  constructor
  · iterate 2 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  have last := out_join (padded w m sp) (sp+w.buf) (w.total-2) 2
  rw [Nat.sub_add_cancel (by omega : 2≤w.total)] at last
  unfold padded at last
  rw [last]
  rw [out_store,out_stable _ _ _ _ _ _ (by omega)]
  rw [show w.total-2=22+w.data+1+w.gap by omega,out_join,out_join _ (sp+w.buf) (22+w.data) 1,
    show sp+w.buf+(22+w.data+1)=w.gapAt sp by unfold Format.gapAt;omega,
    show sp+w.buf+(22+w.data)=sp+w.r+w.data by omega,out_store,
    out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by unfold Format.gapAt;omega),
    out_join m (sp+w.buf) 22 w.data,show sp+w.buf+22=sp+w.r by omega,a,d,g,text,← tail h]
  simp only [List.append_assoc]

def Pad (w : Format) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 w.stop → s.regs 4=BitVec.ofNat 64 sp →
    sp+w.localSz≤2^47 → s.mem.accessible sp w.localSz true →
    ReachesRet image (BitVec.ofNat 64 w.compress) s fun t =>
      t.regs=s.regs ∧ t.mem=padded w s.mem sp

macro "pad_values " u:term " keys " q:term " variant " c:term " toPC " k:term : tactic => `(tactic| (
  intro s sp pc h4 hs hw
  simp [$u:term] at pc hs hw ⊢
  janus64_run until [$k:term]
  simp [padded,Format.data,Format.r,Format.lastBits,$q:term,Variant.l,Variant.n,$c:term,Nat.add_assoc]))

theorem pad16 : Pad u16 := by pad_values u16 keys q16 variant Portable.b16 toPC 0x20af37
theorem pad24 : Pad u24 := by pad_values u24 keys q24 variant Portable.b24 toPC 0x211336
theorem pad32 : Pad u32 := by pad_values u32 keys q32 variant Portable.b32 toPC 0x217b5c
end Sha.Thash
end HarnessX86.Process
