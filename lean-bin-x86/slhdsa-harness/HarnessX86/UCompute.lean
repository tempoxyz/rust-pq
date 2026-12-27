import HarnessX86.UMessage
import HarnessX86.USmall
import HarnessX86.UFirst
import HarnessX86.UBigOut
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

theorem compute16 : Compute u16 := by
  intro s t z pk msg e pc hold x cache data
  obtain ⟨t4,home,save⟩ := hold
  have t3 : t.regs 3=BitVec.ofNat 64 z.ctx := home
  have ct := e.ctxHi
  have hi : z.sp+1008≤2^47 := e.hi
  have lo := e.lo
  have hw : t.mem.accessible (z.sp-280) 1232 true := e.wr (by omega) (by change _≤z.sp+1008;omega)
  have hr : t.mem.accessible (z.ctx+64) 32 false :=
    accessible_mono _ e.ctxR (by omega) (by omega)
  refine chain (load16 t z.sp z.ctx pc t4 t3 (x rfl) (by omega) hr
    cache.first (Seed.short_len _ _)) ?_
  rintro u up ⟨u4,u1,r,mu⟩
  refine chain (runSmall (i:=0) (v:=Seed.short pk u16.q.n) (msg:=msg) 10 (by decide) rfl up u4 u1 (by rw [Digest.D32.nilRun];exact r)
    (by omega) (by omega) (by rw [mu];exact hw) (by rw [mu];exact e.rom)
    (by rw [mu];exact data)) ?_
  rintro y yp ⟨y4,ry,f⟩
  rw [mu] at f
  have re : y.mem.readLE (z.sp+40) 8=z.dst := by
    rw [f.readLE _ _ (by simp [narrow] <;> omega)];exact save rfl
  refine (output16 y z.sp z.dst yp y4 e.dstHi (by omega) ry re
    ((f.accessible _ _ _).trans (accessible_mono _ hw (by omega) (by omega)))
    ((f.accessible _ _ _).trans e.wd) (Digest.D32.run_len _ _ _ (Seed.short_len _ _))).mono ?_
  rintro w ⟨w4,g,o⟩
  refine ⟨w4,?_,f.trans g ?_,?_⟩
  · simp [Keep,u16,q16,Variant.n,Portable.b16]
  · simp [effect,u16,q16,Variant.n,Portable.b16,narrow];intros;omega
  · rw [running,ite_eq_left (by decide),show u16.total/64=10 by decide]
    exact o

theorem compute24 : Compute u24 := by
  intro s t z pk msg e pc hold _ cache data
  obtain ⟨t4,home,_⟩ := hold
  simp [Home,u24,q24,Variant.n,Portable.b24] at home
  have lo := e.lo
  have hi : z.sp+2480≤2^47 := e.hi
  have ce : z.ctx+(96+24)≤2^47 := e.ctxHi
  have ne : z.sp+2480≤z.ctx ∨ z.ctx+(96+24)≤z.sp-1400 := e.ctx
  have big : Big t.mem z.sp 72 :=
    ⟨by decide,e.align,lo,by omega,e.wr (by omega) (by change _≤z.sp+2480;omega),e.rom⟩
  refine chain (runBig launch24 (by decide) path24 big (by decide) (by decide) pc t4
    home.2.1 (by omega) (by omega) (accessible_mono _ e.ctxR (by omega) (by omega))
    (cache.second (by decide)) (Seed.long_len _ _) (msg:=msg) data) ?_
  rintro u up ⟨u4,u3,u5,u13,f,b⟩
  refine (finish24 u z.sp z.dst up u4 (u3.trans home.1) (by omega) e.dstHi
    ((f.accessible _ _ _).trans (big.access (by omega) (by omega)))
    ((f.accessible _ _ _).trans e.wd) b (Digest.D64.run_len _ _ _ (Seed.long_len _ _))).mono ?_
  rintro y ⟨y4,y5,y13,g,o⟩
  refine ⟨y4,?_,f.trans g ?_,?_⟩
  · simp [Keep,u24,q24,Variant.n,Portable.b24,y5,u5,y13,u13,home]
  · simp [effect,u24,q24,Variant.n,Portable.b24,wide];intros;omega
  · rw [running,ite_eq_right (by decide),show u24.total/128=10 by decide]
    exact o

theorem compute32 : Compute u32 := by
  intro s t z pk msg e pc hold _ cache data
  obtain ⟨t4,home,_⟩ := hold
  simp [Home,u32,q32,Variant.n,Portable.b32] at home
  have lo := e.lo
  have hi : z.sp+2480≤2^47 := e.hi
  have ce : z.ctx+(96+32)≤2^47 := e.ctxHi
  have ne : z.sp+2480≤z.ctx ∨ z.ctx+(96+32)≤z.sp-1400 := e.ctx
  have big : Big t.mem z.sp 64 :=
    ⟨by decide,e.align,lo,by omega,e.wr (by omega) (by change _≤z.sp+2480;omega),e.rom⟩
  refine chain (runBig launch32 (by decide) path32 big (by decide) (by decide) pc t4
    home.2.1 (by omega) (by omega) (accessible_mono _ e.ctxR (by omega) (by omega))
    (cache.second (by decide)) (Seed.long_len _ _) (msg:=msg) data) ?_
  rintro u up ⟨u4,u3,u5,u13,f,b⟩
  refine (finish32 u z.sp z.dst up u4 (u3.trans home.1) (by omega) e.dstHi
    ((f.accessible _ _ _).trans (big.access (by omega) (by omega)))
    ((f.accessible _ _ _).trans e.wd) b (Digest.D64.run_len _ _ _ (Seed.long_len _ _))).mono ?_
  rintro y ⟨y4,y5,y13,g,o⟩
  refine ⟨y4,?_,f.trans g ?_,?_⟩
  · simp [Keep,u32,q32,Variant.n,Portable.b32,y5,u5,home]
  · simp [effect,u32,q32,Variant.n,Portable.b32,wide];intros;omega
  · rw [running,ite_eq_right (by decide),show u32.total/128=18 by decide]
    exact o

end Sha.Thash
end HarnessX86.Process
