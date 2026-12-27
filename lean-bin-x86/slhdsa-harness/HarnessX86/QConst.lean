import HarnessX86.QConfig
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Keys
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b base first last : Nat}
variable {q : Variant} {z : Args}

/-- A WOTS+ call using the constant start/end arrays in the loaded program. -/
theorem runConst (l : Shape q) (s t : State) (sp d a last steps ret : Nat)
    (pc : t.rip=BitVec.ofNat 64 q.code.entry) (h4 : t.regs 4=BitVec.ofNat 64 (sp-8))
    (h7 : t.regs 7=BitVec.ofNat 64 (a+Seed.smallAt q.n)) (h6 : t.regs 6=BitVec.ofNat 64 d)
    (h2 : t.regs 2=BitVec.ofNat 64 q.l) (h1 : t.regs 1=0x200388#64)
    (h8 : t.regs 8=67#64) (h9 : t.regs 9=BitVec.ofNat 64 last)
    (mt : t.mem=(s.mem.writeLE sp 8 67).writeLE (sp-8) 8 ret)
    (lo : 0x227db0≤sp-728) (hi : sp+8≤2^47) (al : sp%16=0)
    (hrt : ret<2^47) (hd : d+64*q.l≤2^47) (hd0 : sp+8≤d)
    (ha : a+(96+q.n)≤2^47) (ne : sp+8≤a ∨ a+(96+q.n)≤sp-728)
    (hs : s.mem.accessible (sp-728) 736 true)
    (wd : s.mem.accessible d (64*q.l) true) (ra : s.mem.accessible a (96+q.n) false)
    (rom : Constants s.mem) (cached : Seed.Cached s.mem a q.n pk)
    (hc : counts s.mem last 67 steps) (lc : 0x200260≤last) (uc : last+268≤0x2034ec) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-728,sp+8),(d,d+64*q.l)] ∧
      ∀ j,j<q.l → outBytes u.mem (d+64*j) 64=
        Portable.transform (Seed.short pk q.n) q.n (outBytes s.mem (d+64*j) 64) 0 steps := by
  let x := {s with mem:=s.mem.writeLE sp 8 67}
  have f : MemFrame s.mem x.mem [(sp,sp+8)] := memFrame_writeLE' _ _ _ _
  have r := rom.pass f (by simp;omega)
  have b := cached.pass f (by simp;omega)
  have cnt := l.cap
  have frame := l.frame
  have read := l.read
  have mem : x.mem.readLE sp 8=67 := by simp only [x,readLE_writeLE_self]
  have ac : x.mem.accessible (a+Seed.smallAt q.n) 32 false :=
    (f.accessible _ _ _).trans (accessible_mono _ ra (by omega) (by omega))
  have fn := Portable.call l.real x t sp d q.l 0x200388 last (a+Seed.smallAt q.n) 67 67 ret
    pc h4 h7 h6 h2 h1 h8 h9 mt mem cnt cnt (by decide) (by decide) l.pos
    (by omega) (by omega) hi al hrt hd (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ((f.accessible _ _ _).trans (accessible_mono _ hs (by omega) (by omega)))
    ((f.accessible _ _ _).trans wd) (accessible_mono _ r.rom.read (by decide) (by omega))
    (accessible_mono _ r.rom.read lc (by omega)) ac r b.first (Seed.short_len _ _)
  refine fn.mono ?_
  rintro u ⟨u4,gu,fu,out⟩
  refine ⟨u4,gu,f.trans fu (by simp;intros;omega),?_⟩
  intro j hj
  have h := out j hj
  rw [bytes_frame f _ _ (by simp;omega),const0 r.rom _ (by omega),
    f.readLE _ _ (by simp;omega),hc _ (by omega)] at h
  exact h

end Sha.Keys
end HarnessX86.Process
