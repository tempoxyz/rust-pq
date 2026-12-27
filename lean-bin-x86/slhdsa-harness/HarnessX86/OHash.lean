import HarnessX86.OCall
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


def width (wide : Bool) := if wide then 64 else 32
def iv (wide : Bool) := if wide then 0x200348 else 0x200328
def entry (wide : Bool) := if wide then 0x211be0 else 0x20b810
def sha (wide : Bool) : Bytes → Bytes := if wide then Spec.sha512 else Spec.sha256

theorem length_sha (wide : Bool) (xs : Bytes) : (sha wide xs).length=width wide := by
  cases wide
  · rw [show sha false xs=Spec.sha256 xs by rfl,← S32.standard]
    exact S32.size _ _ _ rfl
  · rw [show sha true xs=Spec.sha512 xs by rfl,← S64.standard]
    exact S64.size _ _ _ rfl

def Invoke (wide : Bool) (s t : State) (sp d a len ret : Nat) :=
  t.rip=BitVec.ofNat 64 (entry wide) ∧ t.regs 4=BitVec.ofNat 64 (sp-8) ∧
  t.regs 7=BitVec.ofNat 64 d ∧ t.regs 6=BitVec.ofNat 64 (iv wide) ∧ t.regs 2=0#64 ∧
  t.regs 1=BitVec.ofNat 64 a ∧ t.regs 8=BitVec.ofNat 64 len ∧ t.mem=s.mem.writeLE (sp-8) 8 ret

/-- A call through the linked SHA routine using the ELF's actual IV. -/
theorem call (wide : Bool) (s t : State) (sp origin d a len ret : Nat)
    (inv : Invoke wide s t sp d a len ret)
    (hr : ret<2^47) (e : Window sp origin d a len (width wide) s.mem) (small : len<2^32) :
    result s sp origin d (width wide) ret t (sha wide (outBytes s.mem a len)) := by
  obtain ⟨pc,h4,h7,h6,h2,h1,h8,mt⟩ := inv
  have lo := e.lo
  have bot : 0x227db0≤bssEnd := by decide
  cases wide
  · simp only [sha,Bool.false_eq_true,ite_false,← S32.standard]
    exact S32.call s t sp origin d 0x200328 a len 0 ret _ pc h4 h7 h6 h2 h1 h8 mt hr e
      (accessible_mono _ e.rom.rom.read (by decide) (by decide)) (by decide) (by omega)
      (ivBank e.rom.rom) rfl small rfl
  · simp only [sha,ite_true,← S64.standard]
    exact S64.call s t sp origin d 0x200348 a len 0 ret _ pc h4 h7 h6 h2 h1 h8 mt hr e
      (Seed.ivAccess e.rom.rom) (by decide) (by omega) (Seed.ivBank e.rom.rom) rfl small rfl


end Sha.Stream
end HarnessX86.Process
