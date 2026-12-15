import HarnessX86.OStream32
import HarnessX86.OStream64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Stream
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}


variable {p : Nat}

def changeSet (sp origin d sz : Nat) :=
  [(sp-1816,sp),(d,d+sz),(Arena.base+origin,cursor+8)]

def result (s : State) (sp origin d sz ret : Nat) (t : State) (xs : Bytes) :=
  ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
    u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧ MemFrame s.mem u.mem (changeSet sp origin d sz) ∧
    (∃ last, origin≤last ∧ last≤origin+1040 ∧ Pool u.mem last) ∧ outBytes u.mem d sz=xs

structure Window (sp origin d a len sz : Nat) (m : Memory) : Prop where
  lo : bssEnd+1816≤sp
  hi : sp≤2^47
  al : sp%16=0
  wr : m.accessible (sp-1816) 1816 true
  out : m.accessible d sz true
  outHi : d+sz≤2^47
  above : sp≤d
  src : m.accessible a len false
  top : a+len≤2^47
  apart : a+len≤sp-1816 ∨ sp≤a
  safe : a+len≤Arena.base+origin ∨ cursor+8≤a
  room : origin+1040≤limit
  pool : Pool m origin
  rom : Constants m

theorem start (e : Window sp origin d a len sz s.mem)
    (hf : frame=416 ∨ frame=208) (small : len+prev<2^32) (iv : s.mem.accessible p sz false)
    (hi : p+sz≤2^47) (sep : p+sz≤sp-1816 ∨ sp≤p)
    (mt : t.mem=s.mem.writeLE (sp-8) 8 ret) (hr : ret<2^47) :
    let z : Args := ⟨sp-frame,origin,d,p,a,len,prev⟩
    Space z frame sz t.mem ∧ Pool t.mem origin ∧ MemFrame s.mem t.mem [(sp-8,sp)] ∧
    t.mem.readLE (sp-8) 8=ret := by
  intro z
  have lo := e.lo
  have top := e.hi
  have al := e.al
  have ho := e.above
  have ha := e.apart
  have g : MemFrame s.mem t.mem [(sp-8,sp)] := by
    rw [mt]
    exact memFrame_write_in (MemFrame.refl _ _) _ _ _ (by simp;intros;omega)
  have ce := Buffer.floor.2.1
  have bot : 0x227db0≤bssEnd := by decide
  refine ⟨?_,e.pool.pass g (by simp;omega) (by simp;omega),g,?_⟩
  · refine ⟨?_,?_,?_,(g.accessible _ _ _).trans (accessible_mono _ e.wr ?_ ?_),
      (g.accessible _ _ _).trans e.out,e.outHi,?_,(g.accessible _ _ _).trans iv,hi,?_,
      (g.accessible _ _ _).trans e.src,e.top,?_,e.safe,small,e.room,e.rom.pass g (by simp;omega)⟩ <;>
      simp only [z] <;> omega
  · rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

theorem iv256 : readTable (roTail.drop (0x200328-0x200260)) 4 8 =
    Spec.SHA256.H0.map BitVec.toNat := by decide +kernel

theorem ivBank (c : Rom m) : Bank m 0x200328 Spec.SHA256.H0 := by
  intro i hi
  have h : i<8 := hi
  rw [c.eq _ _ (by omega) (by omega)]
  exact asTable _ _ _ _ iv256 rfl (by decide) h

theorem S32.call (s t : State) (sp origin d p a len prev ret : Nat) (v : List Spec.SHA256.Word)
    (pc : t.rip=0x20b810#64) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d) (h6 : t.regs 6=BitVec.ofNat 64 p)
    (h2 : t.regs 2=BitVec.ofNat 64 prev) (h1 : t.regs 1=BitVec.ofNat 64 a)
    (h8 : t.regs 8=BitVec.ofNat 64 len) (mt : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (hr : ret<2^47) (e : Window sp origin d a len 32 s.mem)
    (iv : s.mem.accessible p 32 false) (hi : p+32≤2^47) (sep : p+32≤sp-1816 ∨ sp≤p)
    (b : Bank s.mem p v) (hv : v.length=8) (small : len+prev<2^32) (pv : prev%64=0) :
    result s sp origin d 32 ret t (S32.hash v prev (outBytes s.mem a len)) := by
  have lo := e.lo
  have ap := e.apart
  obtain ⟨space,pool0,g,ra⟩ := start (frame:=416) e (by decide) small iv hi sep mt hr
  have h : sp-416+408=sp-8 := by omega
  refine (S32.correct space pool0 pc (by simp only [h];exact h4) ⟨h7,h6,h2,h1,h8⟩
    (b.pass g (by simp [hv];omega)) hv pv ret (by simp only [h];exact ra) hr).mono ?_
  rintro u ⟨u4,gu,fu,pool1,digest⟩
  simp only [Args.bytes,Args.changes,Args.frameWrites,Nat.sub_add_cancel (show 416≤sp by omega)] at u4 fu digest
  rw [bytes_frame g _ _ (by simp;omega)] at digest
  exact ⟨u4,gu,g.trans fu (by simp [changeSet];intros;omega),pool1,digest⟩

theorem S64.call (s t : State) (sp origin d p a len prev ret : Nat) (v : List Spec.SHA512.Word)
    (pc : t.rip=0x211be0#64) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 d) (h6 : t.regs 6=BitVec.ofNat 64 p)
    (h2 : t.regs 2=BitVec.ofNat 64 prev) (h1 : t.regs 1=BitVec.ofNat 64 a)
    (h8 : t.regs 8=BitVec.ofNat 64 len) (mt : t.mem=s.mem.writeLE (sp-8) 8 ret)
    (hr : ret<2^47) (e : Window sp origin d a len 64 s.mem)
    (iv : s.mem.accessible p 64 false) (hi : p+64≤2^47) (sep : p+64≤sp-1816 ∨ sp≤p)
    (b : Bank s.mem p v) (hv : v.length=8) (small : len+prev<2^32) (pv : prev%128=0) :
    result s sp origin d 64 ret t (S64.hash v prev (outBytes s.mem a len)) := by
  have lo := e.lo
  have ap := e.apart
  obtain ⟨space,pool0,g,ra⟩ := start (frame:=208) e (by decide) small iv hi sep mt hr
  have h : sp-208+200=sp-8 := by omega
  refine (S64.correct space pool0 pc (by simp only [h];exact h4) ⟨h7,h6,h2,h1,h8⟩
    (b.pass g (by simp [hv];omega)) hv pv ret (by simp only [h];exact ra) hr).mono ?_
  rintro u ⟨u4,gu,fu,pool1,digest⟩
  simp only [Args.bytes,Args.changes,Args.frameWrites,Nat.sub_add_cancel (show 208≤sp by omega)] at u4 fu digest
  rw [bytes_frame g _ _ (by simp;omega)] at digest
  exact ⟨u4,gu,g.trans fu (by simp [changeSet];intros;omega),pool1,digest⟩

end Sha.Stream
end HarnessX86.Process
