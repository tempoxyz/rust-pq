import HarnessX86.OPrefix64
import HarnessX86.OExit64
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 600000
set_option maxRecDepth 16000

namespace Sha.Stream.S64
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA512 (Word compress blockAt)
open Digest.D64 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

theorem finishBlocks (e : Space z 208 64 s.mem) (pool : Pool s.mem z.origin)
    (pc : s.rip=0x211ca1#64) (g : readAt z s (bytesDone z)) (bk : book z s.mem)
    (b : Bank s.mem (z.sp+64) v) (hv : v.length=8) :
    ReachesRet image 0x211da4 s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ t.mem.readLE (z.sp+136) 8=z.d ∧
      MemFrame s.mem t.mem (Stage z 152) ∧ (∃ last,z.origin≤last ∧ last≤z.origin+1040 ∧ Pool t.mem last) ∧
      Bank t.mem (z.sp+64) (run v (chunk z s.mem) ((chunk z s.mem).length/128)) := by
  have lo := e.low
  have hi := e.top
  have bot : 0x227db0≤bssEnd := by decide
  have ce := Buffer.floor.2.1
  have ct := Buffer.floor.2.2.1
  have ini : Tail.enter Tail.long (z.job (bytesDone z)) s :=
    ⟨g.1,bk.2,g.2.1,g.2.2.1,g.2.2.2⟩
  obtain ⟨te,sz⟩ := chunk_spec e
  refine chain (Tail.run (Or.inr rfl) te ini pool pc) ?_
  rintro t tp ⟨ft,p,o,post⟩
  let ys := chunk z s.mem
  have r : Tail.Output Tail.long (z.job (bytesDone z)) s t p o ys := post
  have f : MemFrame s.mem t.mem [(z.sp-120,z.sp+24),(Arena.base+z.origin,cursor+8)] :=
    ft.mono (by simp [Tail.footprint,Tail.Kind.d,Args.job,Tail.long];intros;omega)
  have et := e.pass f (by simp;have := Buffer.floor.1;omega)
  have rd := r.high
  have d : Arena.base+z.origin≤p := r.low
  have l : ys.length=128 ∨ ys.length=256 := sz
  have room : Room z.sp p ys.length t.mem :=
    ⟨by omega,by omega,e.align,et.wr (by omega) (by omega),r.pool.rd (by omega) (by omega),
     by omega,by omega,et.rom⟩
  have regsT : regs true t z.sp p ys.length 0 :=
    ⟨r.regs.1,r.regs.2.2.2.2.1,r.regs.2.2.2.2.2,r.regs.2.1,r.regs.2.2.1,r.regs.2.2.2.1⟩
  have bt := b.pass f (by simp [hv];omega)
  refine (allBlocks (pad:=true) room tp regsT bt hv r.value (by omega) (by omega) (by omega)).mono ?_
  rintro u ⟨gu,fu,bu⟩
  have ff := f.trans fu (rs'':=Stage z 152) (by simp [Stage,area];intros;omega)
  have poolU := r.pool.pass fu (by simp [area];omega) (by simp [area];omega)
  exact ⟨gu.1.1,(fu.readLE _ _ (by simp [area])).trans ((f.readLE _ _ (by simp;omega)).trans bk.1),ff,
    ⟨o,r.past,r.cost,poolU⟩,bu⟩

theorem ready (e : Space z 208 64 s.mem) (pool : Pool s.mem z.origin)
    (pc : s.rip=0x211be0#64) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+200)) (r : z.regs s)
    (b : Bank s.mem z.p v) (hv : v.length=8) (pv : z.prev%128=0) :
    Ready z 152 0x211e0b 64 s (hash v z.prev (z.bytes s.mem)) := by
  have lo := e.low
  have ce := Buffer.floor.2.1
  refine chain (prefixDone e pc h4 r b hv) ?_
  rintro t tp ⟨rt,bk,sl,ft,bt⟩
  have et := e.keepStack ft
  have eq := e.read ft
  rw [← eq] at bt
  refine chain (finishBlocks et (e.pool ft pool) tp rt bk bt (run_len _ _ _ hv)) ?_
  rintro u up ⟨u4,d,fu,⟨last,lb,ub,p⟩,bu⟩
  have f := ft.trans fu (rs'':=z.frameWrites 208) (by simp [Stage,Args.stk,Args.frameWrites];intros;omega)
  have su := slots.frame sl fu (by simp [Stage];omega)
  refine (publish u z up u4 d (e.keep f) bu (run_len _ _ _ (run_len _ _ _ hv))).mono ?_
  rintro w ⟨w4,fw,val⟩
  obtain ⟨sw,fr,pw⟩ := finishWrite (localSz:=152) e su f p fw
  rw [chunk_eq et pv v,eq] at val
  exact ⟨w4,sw,fr,⟨last,lb,ub,pw⟩,val⟩

/-- Arbitrary byte input, including empty and exact block multiples, and
    arbitrary initial chaining words with a block-aligned prefix length. -/
theorem correct (e : Space z 208 64 s.mem) (pool : Pool s.mem z.origin)
    (pc : s.rip=0x211be0#64) (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+200)) (r : z.regs s)
    (b : Bank s.mem z.p v) (hv : v.length=8) (pv : z.prev%128=0)
    (ret : Nat) (ra : s.mem.readLE (z.sp+200) 8=ret) (hr : ret<2^47) :
    Done z 208 ret 64 s (hash v z.prev (z.bytes s.mem)) :=
  exit ret64 e (ready e pool pc h4 r b hv pv) ret ra hr

end Sha.Stream.S64
end HarnessX86.Process
