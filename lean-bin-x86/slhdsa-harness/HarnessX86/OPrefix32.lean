import HarnessX86.OEntry32
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 650000
set_option maxRecDepth 16000

namespace Sha.Stream.S32
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Spec.SHA256 (Word compress blockAt)
open Digest.D32 (run run_len serialize)
variable {v : List Word}
variable {z : Args} {frame sz : Nat}

variable {pad : Bool}

def full (z : Args) := z.len/64
def bytesDone (z : Args) := 64*full z

theorem prefixDone (e : Space z 416 32 s.mem) (pc : s.rip=0x20b810#64)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+408)) (r : z.regs s)
    (b : Bank s.mem z.p v) (hv : v.length=8) :
    ReachesRet image 0x20b9b4 s fun t =>
      readAt z t (bytesDone z) (run v (z.bytes s.mem) (full z)) ∧ book z t.mem ∧ savedSlots z s t.mem 360 ∧
      MemFrame s.mem t.mem (z.stk 416) := by
  have lo := e.low
  have hi := e.top
  have bot : 0x227db0≤bssEnd := by decide
  have sep := e.apart
  have sz := e.small
  refine chain (enter s z pc h4 r e b hv) ?_
  rintro t tp ⟨t4,t2,t1,tv,mt⟩
  obtain ⟨f,sl,bk,p⟩ := initFacts e
  by_cases lt : z.len<64
  · rw [ite_eq_left lt] at tp mt
    refine ReachesRet.done tp ?_
    rw [bytesDone,full,Nat.div_eq_of_lt lt,Digest.D32.nilRun]
    rw [← mt] at f sl bk p
    exact ⟨⟨t4,t2,t1,p,tv⟩,bk,sl,f⟩
  rw [ite_eq_right lt] at tp mt
  obtain ⟨t0,ax,mt⟩ := mt
  obtain ⟨ft,ht⟩ := shadow_ok (home s z) z.sp v
  rw [← mt] at ft ht
  have k := f.trans ft (rs'':=z.stk 416) (by simp [Args.stk,small];intros;omega)
  have et := e.keepStack k
  have room : Room z.sp z.a z.len t.mem :=
    ⟨by omega,by omega,et.wr (by omega) (by omega),et.src,e.hi,by omega,et.rom⟩
  have rt : regs false t z.sp z.a z.len 0 v :=
    ⟨t4,t1,tv,⟨(ft.readLE _ _ (by simp [small])).trans p.1,(ft.readLE _ _ (by simp [small])).trans p.2⟩,
      t2,t0,ax,ht⟩
  refine (allBlocks (pad:=false) room tp rt (e.read k)
    (by omega) (by omega) (by intro a;contradiction)).mono ?_
  rintro u ⟨⟨u4,u1,uv,pv,u2,_⟩,fu⟩
  have l := ft.trans fu (rs'':=area z.sp) (by simp [area,small];intros;omega)
  exact ⟨⟨u4,u2,u1,pv,uv⟩,bk.pass l,slots.frame sl l (by simp [area]),
    k.trans fu (by simp [Args.stk,area];intros;omega)⟩

def chunk (z : Args) (m : Memory) := Tail.short.padded (z.job (bytesDone z))
  (Tail.suffix (z.job (bytesDone z)) m)

theorem chunk_spec (e : Space z 416 32 m) :
    Tail.Space Tail.short (z.job (bytesDone z)) m ∧
    ((chunk z m).length=64 ∨ (chunk z m).length=128) := by
  have a : bytesDone z≤z.len := by unfold bytesDone full;omega
  have b : z.len-bytesDone z<64 := by unfold bytesDone full;omega
  have g := e.tail (q:=Tail.short) (by decide) a b
  exact ⟨g,(Tail.sizes (Or.inl rfl) g (out_len m (z.job (bytesDone z)).endPtr _)).2⟩

theorem chunk_eq (e : Space z 416 32 m) (prev : z.prev%64=0) (v : List Word) :
    serialize (run (run v (z.bytes m) (full z)) (chunk z m) ((chunk z m).length/64)) =
      hash v z.prev (z.bytes m) :=
  job _ (chunk_spec e).1 (full z) rfl prev v

end Sha.Stream.S32
end HarnessX86.Process
