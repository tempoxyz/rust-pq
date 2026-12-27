import HarnessX86.MGComplete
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

/-- SHA-256 MGF1, including its second counter block for the fast
    variant and the inlined return from H_msg. -/
theorem inline32 (s0 s : State) (sp d seed origin want ret : Nat)
    (pc : s.rip=0x208584#64) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (h12 : s.regs 12=BitVec.ofNat 64 seed) (h15 : s.regs 15=32#64)
    (l : s.mem.readLE (sp+24) 8=want) (dd : s.mem.readLE (sp+104) 8=d)
    (sl : slots s0 s.mem (sp+408) pushes)
    (e : Scratch.Space sp 464 s.mem) (p : Pool s.mem origin)
    (b : Bounds sp seed 64 origin) (val0 : outBytes s.mem seed 64=xs)
    (wi : 8≤want) (hw : want≤64) (lb : sp+464≤d) (hd : d+24≤2^47)
    (wd : s.mem.accessible d 24 true) (ra : s.mem.readLE (sp+456) 8=ret)
    (hr : ret<2^47) : Complete false s0 s sp d origin want ret xs := by
  have hi := e.high
  have hs := b.seedHi
  have he := p.free
  have hc := Buffer.floor
  refine complete (wide:=false) s0 e p b val0 wi hw lb hd wd ra hr ?_
  refine (begin32 s sp seed want pc h4 h12 h15 l wi hw (by omega) (e.wr (by omega) (by omega))).mono ?_
  rintro t ⟨t4,tg,mt⟩
  exact ⟨t4,tg,by rw [mt];exact init32 _ _ _ _ _ _ sl (by omega) l dd⟩

/-- Whole out-of-line SHA-512 MGF1 routine on the seed and output range
    used by H_msg. No idealized allocator or hash call is assumed. -/
theorem shared64 (s : State) (sp d seed len origin want ret : Nat)
    (pc : s.rip=0x2127d0#64) (h4 : s.regs 4=BitVec.ofNat 64 (sp+184))
    (h7 : s.regs 7=BitVec.ofNat 64 d) (h6 : s.regs 6=BitVec.ofNat 64 seed)
    (h2 : s.regs 2=BitVec.ofNat 64 len) (h1 : s.regs 1=BitVec.ofNat 64 want)
    (e : Scratch.Space sp 192 s.mem) (p : Pool s.mem origin)
    (b : Bounds sp seed len origin) (val0 : outBytes s.mem seed len=xs)
    (wi : 8≤want) (hw : want≤64) (lb : sp+192≤d) (hd : d+24≤2^47)
    (wd : s.mem.accessible d 24 true) (ra : s.mem.readLE (sp+184) 8=ret)
    (hr : ret<2^47) : Complete true s s sp d origin want ret xs := by
  have hi := e.high
  have hs := b.seedHi
  have he := p.free
  have hc := Buffer.floor
  refine complete (wide:=true) s e p b val0 wi hw lb hd wd ra hr ?_
  refine (begin64 s sp seed len d want pc h4 h7 h6 h2 h1 wi hw hi (e.wr (by omega) (by omega))).mono ?_
  rintro t ⟨t4,tg,mt⟩
  exact ⟨t4,tg,by rw [mt];exact init64 _ _ _ _ _ _ (by omega) hd hw⟩


end Sha.Mgf
end HarnessX86.Process
