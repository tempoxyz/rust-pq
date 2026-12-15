import HarnessX86.DDeliver
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}

/-- Generic indirect-copy call, including its temporary stack word. -/
theorem move (s t : State) (sp d a len ret : Nat) (pc : t.rip = 0x205990#64)
    (r4 : t.regs 4=BitVec.ofNat 64 (sp-8)) (r7 : t.regs 7=BitVec.ofNat 64 d)
    (r6 : t.regs 6=BitVec.ofNat 64 a) (r2 : t.regs 2=BitVec.ofNat 64 len)
    (mt : t.mem = s.mem.writeLE (sp-8) 8 ret)
    (lo : 8 ≤ sp) (hs : sp ≤ 2^47) (hr : ret<2^47)
    (hd : d+len≤2^47) (ha : a+len≤2^47)
    (na : sp≤a ∨ a+len≤sp-8) (nd : sp≤d ∨ d+len≤sp-8)
    (ne : d+len≤a ∨ a+len≤d)
    (wd : s.mem.accessible d len true) (ra : s.mem.accessible a len false)
    (hw : s.mem.accessible (sp-8) 8 true) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ u.regs 0=BitVec.ofNat 64 d ∧ saved t u ∧
      MemFrame s.mem u.mem [(sp-8,sp),(d,d+len)] ∧
      outBytes u.mem d len=outBytes s.mem a len := by
  refine (memcpy t pc d a len (sp-8) ret r7 r6 r2 r4 hd ha ne
    (by rw [mt];exact wd) (by rw [mt];exact ra) (by omega) (by omega) hr
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)])
    (by rw [mt];exact accessible_read_of_write _ hw)).mono ?_
  rintro u ⟨u0,u4,g,m⟩
  have f := memFrame_writeLE' s.mem (sp-8) 8 ret
  rw [m,mt]
  refine ⟨by rw [u4,Nat.sub_add_cancel lo],u0.trans r7,g,?_,?_⟩
  · exact f.trans (copy_frame _ _ _ _) (by simp;intros;omega)
  rw [out_copy,bytes_frame f _ _ (by simp;omega)]

theorem part (h : outBytes m1 d len=outBytes m a len) (i n : Nat) (hi : i+n≤len) :
    outBytes m1 (d+i) n=outBytes m (a+i) n := by
  rw [out_take _ _ n (len-i) (by omega),out_drop _ _ _ _ (by omega),
    out_take m _ n (len-i) (by omega),out_drop _ _ _ _ (by omega),h]

end Sha
end HarnessX86.Process
