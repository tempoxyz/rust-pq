import HarnessX86.JPrepare
import HarnessX86.JCopy
import HarnessX86.JContinue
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

theorem withForest (l : Layout v) (move : Call v false) (grow : Continue v)
    (e : Env v z origin s.mem) (b : Pending v z origin ptr (v.n+z.fl) off s.mem xs z.fl)
    (sz : xs.length=v.n) (pc : s.rip=BitVec.ofNat 64 v.nextF) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : live v.mid z s) :
    ReachesRet image (BitVec.ofNat 64 v.nextH) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ live v.last z t ∧ MemFrame s.mem t.mem (work v z origin) ∧
      ∃ p c o, Pending v z origin p c o t.mem (xs++outBytes s.mem z.fp z.fl) z.hl := by
  have := e.safe
  have := e.sum
  have := e.ht
  refine chain (copy l move e b pc h4 r) ?_
  rintro t tp ⟨t4,tr,ft,fe,bt⟩
  have et := e.pass l ft
  rw [sz] at tr
  refine chain (grow t z v.n tp t4 tr et.fixed e.safe.2.2 e.safe.1 (by omega) e.ht (by omega)
    (et.stack (by omega) (by unfold J.frame;omega))) ?_
  rintro u up ⟨req,ug,mu⟩
  have len : (xs++outBytes s.mem (z.src false) (z.size false)).length=v.n+z.fl := by
    rw [List.length_append,out_len,sz];rfl
  rw [← len] at req
  rw [sz] at bt fe
  refine (reserve l (e.pass l fe) bt up req (by omega) e.ht (by omega) l.rets.2.2.2.1 mu).mono ?_
  rintro w ⟨w4,k,fw,pw⟩
  exact ⟨w4,((l.keep _ _ k).2.2 z).2.2.2.1 ug,fe.trans fw (fun _ _ g => ⟨g,g⟩),_,_,_,pw⟩

def firstTwo (v : J) (z : Args) (m : Memory) := rand v z m ++ outBytes m z.fp z.fl

theorem firstTwo_size (v : J) (z : Args) (m : Memory) : (firstTwo v z m).length=v.n+z.fl := by
  rw [firstTwo,List.length_append,rand_size,out_len]

structure First (v : J) : Prop where
  layout : Layout v
  init : Init v
  store : Randomizer v
  move : Call v false
  resume : Continue v

theorem First.run (c : First v) (e : Env v z origin s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 v.entry) (h4 : s.regs 4=BitVec.ofNat 64 z.sp) (r : live v.pre z s) :
    ReachesRet image (BitVec.ofNat 64 v.nextH) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ live v.last z t ∧ MemFrame s.mem t.mem (work v z origin) ∧
      ∃ p a o, Pending v z origin p a o t.mem (firstTwo v z s.mem) z.hl := by
  refine chain (prepare c.layout c.init c.store e pool pc h4 r) ?_
  rintro t tp ⟨t4,tg,ft,p,o,b⟩
  refine (withForest c.layout c.move c.resume (e.pass c.layout ft) b (rand_size ..) tp t4 tg).mono ?_
  rintro u ⟨u4,ug,fu,q⟩
  rw [(source e c.layout ft).2.1] at q
  exact ⟨u4,ug,ft.trans fu (fun _ _ g => ⟨g,g⟩),q⟩

end Serialize
end HarnessX86.Process
