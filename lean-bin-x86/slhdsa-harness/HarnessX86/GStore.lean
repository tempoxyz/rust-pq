import HarnessX86.GParent
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

def Variant.storeMem (k : Variant) (m : Memory) (sp : Nat) : Memory :=
  let dst := sp+k.gap
  let first := m.readLE (sp+k.frame) k.n
  let prf := m.readLE (src+k.n) k.n
  let seed := m.readLE (src+2*k.n) k.n
  let root := m.readLE (sp+k.root) k.n
  let m := m.writeLE dst k.n first
  let m := m.writeLE (dst+k.n) k.n prf
  let m := m.writeLE (dst+2*k.n) k.n seed
  let m := m.writeLE (dst+3*k.n) k.n root
  let m := m.writeLE (dst+128) k.n seed
  m.writeLE (dst+128+k.n) k.n root


def Outputs (k : Variant) (sp : Nat) (s : State) :=
  s.regs 14=BitVec.ofNat 64 (sp+k.gap) ∧
  if k.n=16 then
    s.regs 3=BitVec.ofNat 64 (sp+k.frame) ∧ s.mem.readLE (sp+24) 8=sp+k.gap+128
  else s.regs 3=BitVec.ofNat 64 (sp+k.gap+128) ∧ s.regs 15=BitVec.ofNat 64 (sp+k.frame)

def Store (k : Variant) :=
  ∀ (s : State) (sp : Nat), s.rip=BitVec.ofNat 64 k.nodeRet → s.regs 4=BitVec.ofNat 64 sp →
    Outputs k sp s → bssEnd≤sp → sp+k.gap+192≤2^47 →
    s.mem.accessible sp (k.gap+192) true → s.mem.accessible src 96 false →
    ReachesRet image (BitVec.ofNat 64 k.storesEnd) s fun t =>
      t.regs 4=BitVec.ofNat 64 sp ∧ t.mem=k.storeMem s.mem sp

theorem store16 : Store g16 := by
  intro s sp pc h4 r lo hi hw ha
  simp [Outputs,g16,src,bssEnd,inputBase,inputSize,Nat.add_assoc] at pc r lo hi hw ha ⊢
  obtain ⟨h14,h3,v⟩ := r
  janus64_run until [0x218e3c]
  all_goals simp [Variant.storeMem,src,Nat.add_assoc]


theorem store24 : Store g24 := by
  intro s sp pc h4 r lo hi hw ha
  simp [Outputs,g24,src,bssEnd,inputBase,inputSize,Nat.add_assoc] at pc r lo hi hw ha ⊢
  obtain ⟨h14,h3,v⟩ := r
  janus64_run until [0x218f27]
  all_goals simp [Variant.storeMem,src,Nat.add_assoc]
  rw [highFirst _ s.mem (sp+240) (sp+208) 8,
      highFirst _ s.mem (sp+264) (src+24) 8,
      highFirst _ s.mem (sp+288) (src+48) 8,
      highFirst _ s.mem (sp+312) (sp+8) 8,
      lowFirst _ s.mem (sp+368) (src+48) 8,
      lowFirst _ s.mem (sp+392) (sp+8) 8]

theorem store32 : Store g32 := by
  intro s sp pc h4 r lo hi hw ha
  simp [Outputs,g32,src,bssEnd,inputBase,inputSize,Nat.add_assoc] at pc r lo hi hw ha ⊢
  obtain ⟨h14,h3,v⟩ := r
  janus64_run until [0x21901c]
  all_goals simp [Variant.storeMem,src,Nat.add_assoc]
  rw [highFirst _ s.mem (sp+272) (sp+224) 16,
      highFirst _ s.mem (sp+304) (src+32) 16,
      highFirst _ s.mem (sp+336) (src+64) 16,
      highFirst _ s.mem (sp+368) (sp+8) 16,
      lowFirst _ s.mem (sp+400) (src+64) 16,
      lowFirst _ s.mem (sp+432) (sp+8) 16]
theorem arrays (d : Shape r.k) (q : Valid r) (a : Parent r sp m sk prf pk)
    (b : outBytes m (sp+r.k.root) r.k.n = rootBytes r.p sk pk)
    (eq : m' = r.k.storeMem m sp) :
    KeyArrays r.p (sp+r.k.gap) m' sk prf pk ∧
    MemFrame m m' [(sp+r.k.gap,sp+r.k.gap+192)] := by
  have len : r.p.n = r.k.n := q.hn
  have size := d.size
  rw [eq]
  constructor
  · unfold KeyArrays Spec.slhKeygenInternal Variant.storeMem
    simp only [len]
    rw [show 4*r.k.n = 3*r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) (3*r.k.n) r.k.n,
      show 3*r.k.n = 2*r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) (2*r.k.n) r.k.n,
      show 2*r.k.n = r.k.n+r.k.n by omega, out_join _ (sp+r.k.gap) r.k.n r.k.n,
      out_join _ (sp+r.k.gap+128) r.k.n r.k.n]
    repeat first | rw [out_store] | rw [out_stable _ _ _ _ _ _ (by omega)]
    simp only [out_read,a.secret,a.prf,← Nat.two_mul,a.pubkey,b,rootBytes]
    all_goals trivial
  · unfold Variant.storeMem
    repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _


end Sha.Gen
end HarnessX86.Process
