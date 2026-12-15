import HarnessX86.MGConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

def suffix (m : Memory) (ptr len i : Nat) :=
  m.writeLE (ptr+len) 4 (revBytesNat 4 i)

theorem suffix_ok (h : outBytes m ptr len=xs) (i : Nat) :
    MemFrame m (suffix m ptr len i) [(ptr+len,ptr+len+4)] ∧
    outBytes (suffix m ptr len i) ptr (len+4)=xs++Spec.toByte i 4 := by
  unfold suffix
  constructor
  · exact memFrame_writeLE' ..
  rw [out_join,out_stable _ _ _ _ _ _ (by omega),out_store,leBytes_rev,h]

theorem hashCall (wide : Bool) (s : State) (sp len i ptr : Nat)
    (pc : s.rip=BitVec.ofNat 64 (ready wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len i) (lo : 8≤sp) (hi : sp+top wide≤2^47)
    (hw : s.mem.accessible (sp-8) (8+top wide) true)
    (p : s.mem.readLE (sp+scratch wide+8) 8=ptr) (l : s.mem.readLE (sp+scratch wide+16) 8=len)
    (hb : ptr+len+4≤2^47) (wd : s.mem.accessible (ptr+len) 4 true) (sz : i≤1) :
    ReachesRet image (BitVec.ofNat 64 (Stream.entry wide)) s fun t =>
      track wide t len i ∧ Stream.Invoke wide {s with mem:=suffix s.mem ptr len i} t
        sp (sp+digest wide) ptr (len+4) (hashed wide) := by
  obtain ⟨h15,ri,ru⟩ := g
  have hi32 : i%4294967296=i := Nat.mod_eq_of_lt (by omega)
  cases wide <;> simp [top,ready,scratch,offsetReg,counter,Nat.add_assoc,Stream.entry] at pc hi hw ri ru p l ⊢
  all_goals
    janus64_run until [0x211be0,0x20b810]
    simp [track,counter,offsetReg,Stream.Invoke,Stream.entry,Stream.iv,digest,hashed,
      setRegF,h15,ri,ru,suffix,hi32,Thash.rev_4] <;> bv_omega


end Sha.Mgf
end HarnessX86.Process
