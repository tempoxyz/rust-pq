/- FIPS 205 H_msg on the three SHAKE entry points. No upper bound on the
number of sponge blocks other than the machine address bound; the wired
message has at least the two domain-separation octets. -/
import HarnessX86.HOutput
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}
open Arena
variable {p : Nat} {bs : Bytes}

structure Code (z : H) : Prop where
  front : Front z
  back : Back z

theorem code16 : Code h16 := ⟨front16,back16⟩
theorem code24 : Code h24 := ⟨front24,back24⟩
theorem code32 : Code h32 := ⟨front32,back32⟩

theorem Code.correct (c : Code z) (p : Spec.Params) (family : p.family = .shake)
    (width : p.n = z.n) (np : 0 < p.m) (s : State) (sp d off r seed root a len ret : Nat)
    (e : Space s.mem sp) (g : Shared s.mem off)
    (x : Slice s.mem sp r p.n) (y : Slice s.mem sp seed p.n)
    (w : Slice s.mem sp root p.n) (h : Slice s.mem sp a len)
    (pc : s.rip = BitVec.ofNat 64 z.pc) (r4 : s.regs 4 = BitVec.ofNat 64 (sp+488))
    (r7 : s.regs 7 = BitVec.ofNat 64 d) (r6 : s.regs 6 = BitVec.ofNat 64 p.m)
    (r2 : s.regs 2 = BitVec.ofNat 64 r) (r1 : s.regs 1 = BitVec.ofNat 64 seed)
    (r8 : s.regs 8 = BitVec.ofNat 64 root) (r9 : s.regs 9 = BitVec.ofNat 64 a)
    (ml : s.mem.readLE (sp+496) 8 = len) (hl : 0 < len) (mlim : len < 2^47)
    (away : sp+504 ≤ d) (top : d+24 ≤ 2^47) (dw : s.mem.accessible d 24 true)
    (bound : off+p.m ≤ limit) (hr : ret < 2^47) (ra : s.mem.readLE (sp+488) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      Result s t sp d off p.m (Spec.Hmsg p (outBytes s.mem r p.n) (outBytes s.mem seed p.n)
        (outBytes s.mem root p.n) (outBytes s.mem a len)) := by
  rw [width] at x y w ⊢
  have lm : limit < 2^47 := by decide
  refine bind (c.front.absorb s sp d p.m r seed root a len e g.const x y w h pc r4 r7 r6 r2 r1 r8 r9
    ml hl mlim (by omega) (by omega)) ?_
  intro t pt rt ht
  simp only [Spec.Hmsg,family]
  exact c.back.output s t sp d off p.m ret _ e g pt rt ht away top dw np bound hr ra

end HMsg
end HarnessX86.Process
