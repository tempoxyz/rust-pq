import HarnessX86.PShuffle
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Portable
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Spec.SHA256 (Word schedule compress)
variable {p b h j tag cnt x1 x2 idx stop start dst : Nat} {v : List Word} {pk : Bytes}
variable {c : Code}
variable {b x y : Span}
variable {z : Batch}

theorem finish16 (s : State) (z : Batch) (j u tag : Nat) (b x : Span) (pc : s.rip=0x20a8ec#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (h0 : s.regs 0=BitVec.ofNat 64 u)
    (hu : u%65536=x.get 0 2)
    (r : carried16 s b x) (g : args16 z s.mem)
    (pos : s.mem.readLE (z.sp+8) 8=j) (dst : s.mem.readLE (z.sp+104) 8=z.atBlock j)
    (k : s.mem.readLE (z.sp+48) 4=(tag/65536 &&& 65280))
    (l : s.mem.readLE (z.sp+52) 4=tag/65536%256)
    (front0 : s.mem.readLE z.sp 4=front b tag)
    (ht : tag<2^32)
    (hi : z.sp+664≤2^47) (hw : s.mem.accessible z.sp 664 true) :
    ReachesRet image 0x20a522 s fun t =>
      tail16 z t j b x tag ∧ stable [12,13,14,15] s t ∧
      t.mem=s.mem := by
  obtain ⟨q0,q1,q2,q3⟩ := r
  obtain ⟨blocks,total,first,last⟩ := g
  janus64_run until [0x20a522]
  have tg : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536))=BitVec.ofNat 64 (tag/65536) :=
    bv64 _ _ (by omega)
  have tl : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536%256))=BitVec.ofNat 64 (tag/65536%256) :=
    bv64 _ _ (by omega)
  simp [tail16,setRegF,stable,q0,q1,q2,q3,front0,dst,first,h4,bv16 _ hu,tg,tl]



theorem finish24 (s : State) (z : Batch) (j u tag : Nat) (b x : Span) (pc : s.rip=0x210ccc#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (h0 : s.regs 0=BitVec.ofNat 64 u)
    (hu : u%65536=x.get 0 2)
    (r : carried24 s b x) (g : args24 z s.mem)
    (pos : s.mem.readLE (z.sp+88) 8=j) (dst : s.mem.readLE (z.sp+80) 8=z.atBlock j)
    (k : s.mem.readLE (z.sp+36) 4=(tag/65536 &&& 65280))
    (l : s.mem.readLE (z.sp+40) 4=tag/65536%256)
    (front0 : s.regs 12=BitVec.ofNat 64 (front b tag))
    (ht : tag<2^32)
    (hi : z.sp+648≤2^47) (hw : s.mem.accessible z.sp 648 true) :
    ReachesRet image 0x210943 s fun t =>
      tail24 z t j b x tag ∧
      t.mem=s.mem.writeLE z.sp 4 (x.get 2 4) := by
  obtain ⟨q0,q1,q2⟩ := r
  obtain ⟨blocks,total,first,last⟩ := g
  janus64_run until [0x210943]
  have tg : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536))=BitVec.ofNat 64 (tag/65536) :=
    bv64 _ _ (by omega)
  have tl : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536%256))=BitVec.ofNat 64 (tag/65536%256) :=
    bv64 _ _ (by omega)
  simp [tail24,setRegF,q1,q2,front0,h4,bv16 _ hu,tg,tl]
  simp (disch := omega) only [get_low,Nat.mod_eq_of_lt (x.bound16 2),unpack,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceMul,readLE_writeLE_self,Nat.reducePow,trimGet,true_and]


theorem finish32 (s : State) (z : Batch) (j u tag : Nat) (b x : Span) (pc : s.rip=0x21748e#64)
    (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (h0 : s.regs 0=BitVec.ofNat 64 u)
    (hu : u%65536=x.get 0 2)
    (r : carried32 s b x) (g : args32 z s.mem)
    (pos : s.mem.readLE (z.sp+104) 8=j) (dst : s.mem.readLE (z.sp+96) 8=z.atBlock j)
    (k : s.mem.readLE (z.sp+52) 4=(tag/65536 &&& 65280))
    (l : s.mem.readLE (z.sp+56) 4=tag/65536%256)
    (front0 : s.regs 5=BitVec.ofNat 64 (front b tag))
    (ht : tag<2^32)
    (hi : z.sp+648≤2^47) (hw : s.mem.accessible z.sp 648 true) :
    ReachesRet image 0x2170ac s fun t =>
      tail32 z t j b x tag ∧
      t.mem=(s.mem.writeLE (z.sp+12) 4 (x.get 2 4)).writeLE (z.sp+8) 4 (x.get 6 4) := by
  obtain ⟨q0,q1,q2,q3,q4⟩ := r
  obtain ⟨blocks,total,first,last⟩ := g
  janus64_run until [0x2170ac]
  have tg : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536))=BitVec.ofNat 64 (tag/65536) :=
    bv64 _ _ (by omega)
  have tl : BitVec.setWidth 64 (BitVec.ofNat 32 (tag/65536%256))=BitVec.ofNat 64 (tag/65536%256) :=
    bv64 _ _ (by omega)
  simp [tail32,setRegF,q1,q2,q3,q4,front0,h4,bv16 _ hu,tg,tl]
  simp (disch := omega) only [get_low,Nat.mod_eq_of_lt (x.bound16 2),unpack,pshuf,readLE_writeLE_disjoint,pos,
    Nat.reduceAdd,Nat.reduceMod,Nat.reduceMul,readLE_writeLE_self,Nat.reducePow,trimGet,true_and]

end Sha.Portable
end HarnessX86.Process
