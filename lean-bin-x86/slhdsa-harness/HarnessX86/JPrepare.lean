import HarnessX86.JRandom
import HarnessX86.JReserve
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Serialize
open Arena
variable {v : J} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i a n k x y off origin ptr cap d ret len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def rand (v : J) (z : Args) (m : Memory) := outBytes m (z.sp+v.r) v.n
theorem rand_size (v : J) (z : Args) (m : Memory) : (rand v z m).length=v.n := out_len ..

theorem withR (l : Layout v) (code : Randomizer v) (e : Env v z origin s.mem)
    (b : Pending v z origin (Arena.base+origin) v.n (origin+v.n) s.mem [] v.n)
    (pc : s.rip=BitVec.ofNat 64 v.first) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : live v.pre z s) :
    ReachesRet image (BitVec.ofNat 64 v.nextF) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ live v.mid z t ∧ MemFrame s.mem t.mem (work v z origin) ∧
      ∃ p o, Pending v z origin p (v.n+z.fl) o t.mem (rand v z s.mem) z.fl := by
  have := e.safe
  have lo := e.lo
  have := e.sum
  have := e.ht
  have := e.fors
  have := l.dim
  have := Append.consts
  have := b.pool.free
  refine chain (code s z (Arena.base+origin) pc h4 r e.fixed (by omega) e.al e.safe.1 (by omega)
    (by omega) (by omega) (e.stack (by omega) (by unfold J.frame;omega))
    (b.pool.wr (by omega) (by omega)) b.vec.head b.vec.pointer b.vec.len) ?_
  rintro t tp ⟨req,tg,mt⟩
  obtain ⟨h,f⟩ := Append.commit (a:=z.sp+v.r) b (by omega) (by omega) rfl
  rw [List.nil_append] at h
  have f0 := f.mono (rs':=work v z origin) (by simp [work,Append.changes] <;> intros <;> omega)
  rw [← out_len s.mem (z.sp+v.r) v.n] at req
  refine (reserve l (e.pass l f0) h tp req (by rw [out_len];omega) (by omega)
    (by rw [out_len];omega) l.rets.2.1 mt).mono ?_
  rintro u ⟨u4,k,fu,p⟩
  rw [out_len,show Append.alloc v.n v.n z.fl=v.n+z.fl by unfold Append.alloc;omega] at p
  exact ⟨u4,((l.keep _ _ k).2.2 z).2.1 tg,f0.trans fu (fun _ _ g => ⟨g,g⟩),_,_,p⟩

theorem prepare (l : Layout v) (init : Init v) (code : Randomizer v)
    (e : Env v z origin s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 v.entry) (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (r : live v.pre z s) :
    ReachesRet image (BitVec.ofNat 64 v.nextF) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ live v.mid z t ∧ MemFrame s.mem t.mem (work v z origin) ∧
      ∃ p o, Pending v z origin p (v.n+z.fl) o t.mem (rand v z s.mem) z.fl := by
  refine chain (start l init e pool pc h4 r) ?_
  rintro t tp ⟨t4,rg,ft,b⟩
  refine (withR l code (e.pass l ft) b tp t4 rg).mono ?_
  rintro u ⟨u4,ks,fu,q⟩
  rw [rand,(source e l ft).1] at q
  exact ⟨u4,ks,ft.trans fu (fun _ _ g => ⟨g,g⟩),q⟩

end Serialize
end HarnessX86.Process
