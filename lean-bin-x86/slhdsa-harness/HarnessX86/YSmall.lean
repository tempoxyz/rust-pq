import HarnessX86.YMerge
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tree
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open X (fits Regs Args)
variable {pk sk : Bytes} {p : Spec.Params} {z : Args} {h j side : Nat}
variable {c : Code}

theorem jmp16 (s : State) (pc : s.rip=0x20a9d9#64) :
    ReachesRet image 0x20aa06 s fun t => t.regs=s.regs ∧ t.mem=s.mem := by
  janus64_run until [0x20aa06]

theorem merge16 : Merge n16 := by
  intro s p z pk i h hp e b pc h4 r v _ bi bh
  have hs : z.sp+144+4≤2^47 := e.top
  have lo := e.lo
  have min := floor (h+1)
  have ds : z.sp+144≤z.d := e.dest
  have ct : z.sp+144≤z.seed := e.pkLo
  refine chain (prep16 e pc h4 r v bi bh) ?_
  rintro t tp ⟨t4,g,mt⟩
  let x := {s with mem:=addr16 s.mem z i h}
  have f : MemFrame s.mem x.mem [(z.sp+8,z.sp+36)] := (addr16_ok e bi bh).1
  have addr : adrs x.mem (z.sp+8)=parentAddress z i h := (addr16_ok e bi bh).2
  have ex := e.pass f (by simp;omega)
  have top : n16.frame=144 := rfl
  have env : SmallPair.Room (small z) x.mem := by
    refine ⟨?_,?_,e.hi,e.pkHi,?_,?_,?_,?_,?_,?_,?_,?_,ex.wr ?_ ?_,ex.write,ex.pkRead,
      accessible_read_of_write _ (ex.wr ?_ ?_),accessible_read_of_write _ (ex.wr ?_ ?_),
      accessible_read_of_write _ (ex.wr ?_ ?_),ex.const⟩ <;> simp only [small] <;> omega
  have bn : n16.size=16 := rfl
  have eq : (small z).sp+352=z.sp-8 := by simp [small];omega
  refine chain (SmallPair.call hp.family hp.n x t _ env tp (by rw [eq];exact t4) g
    (b.pass f (by simp [bn];omega)) (ret:=0x20a9d9) (by decide) (by rw [eq];exact mt)) ?_
  rintro u up ⟨u4,_,fu,out⟩
  refine (jmp16 u up).mono ?_
  rintro y ⟨ry,my⟩
  simp only [small] at u4 fu out
  rw [my,ry,u4,Nat.sub_add_cancel (by omega)]
  rw [addr,bytes_frame f _ _ (by simp <;> omega),bytes_frame f _ _ (by simp <;> omega)] at out
  refine ⟨rfl,f.trans fu ?_,?_⟩
  · simp [result,n16,Code.size,Thash.u16,Keys.q16,Keys.Variant.n,Portable.b16];intros;omega
  · have eqr : z.sp+56+16=z.sp+72 := by omega
    unfold pair
    change outBytes u.mem z.d 16=Spec.H p pk _ (outBytes s.mem (z.sp+56) 16 ++ outBytes s.mem (z.sp+56+16) 16)
    rw [eqr];exact out

end Sha.Tree
end HarnessX86.Process
