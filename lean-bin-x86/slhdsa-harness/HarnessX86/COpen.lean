import HarnessX86.CMake
import HarnessX86.CLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

theorem Params.digits (pr : Params r p) (l : Layout r) (size : md.length=r.n) :
    (Spec.wotsDigits p md).length=r.wlen ∧ ∀ d ∈ Spec.wotsDigits p md, d ≤ 15 := by
  rw [Digits.spec p pr.lg pr.l1 pr.l2 (pr.width ▸ l.width.2.2) md (size.trans pr.width.symm)]
  exact ⟨by rw [Digits.digits_length,size],Digits.digits_le md⟩

theorem Init.opened (c : Init r) (pc : s.rip=BitVec.ofNat 64 r.header)
    (e : SignF.Space r.v z.sp s.mem) (start : StartAt r z s origin dp cap off len ds)
    (d : ds.length=r.wlen) (small : ∀ i ∈ ds,i≤15)
    (tre : z.tree<2^64) (lay : z.layer<2^32) (leaf : z.kp<2^32)
    (seed : outBytes s.mem (z.sp+r.v.pk) r.n=pk) (sk0 : outBytes s.mem (z.sp+r.v.sk) r.n=sk) :
    ReachesRet image (BitVec.ofNat 64 r.row) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (initial r z.sp) ∧
      Env r z t.mem off dp ds pk sk ∧ At r z t off 0 [] := by
  have lo := e.lo
  have hi := start.words.addr
  have vf := start.words.fits
  have pos : 0<r.wlen := by unfold C.wlen;omega
  obtain ⟨lb,ub,ub'⟩ := start.words.right start.pool (by omega)
  obtain ⟨bot,eq,edge,_⟩ := Append.consts
  have base : 0x200000+0x27db0 ≤ Arena.base := by decide
  have := start.pool.free
  refine (c.start s z dp pc start.header hi lay leaf tre e.hi (e.wr (by omega) (by omega))
    (start.words.len.trans d) start.words.pointer).mono ?_
  rintro t ⟨row,h6,k,mt⟩
  have f := initialFrame mt
  have rt : t.mem.regions=s.mem.regions := by rw [mt,openM];split <;> rfl
  have et := e.pass f rt (by simp [initial];omega)
  have pool := start.pool.pass f (by simp [initial];omega) (by simp [initial];omega)
  have values := start.words.values.pass f (by simp [initial];omega)
  have book := c.facts z dp s.mem hi tre lay leaf start.header.2.2.2
  dsimp only at book
  rw [← mt] at book
  obtain ⟨ly,tr,kp,tab,total,layer,a,cache,c0,p1,l0⟩ := book
  obtain ⟨ks,kp0⟩ := c.keys z.sp
  exact ⟨k,f,⟨et,⟨(bytes_frame f _ _ kp0).trans seed,(bytes_frame f _ _ ks).trans sk0,ly,tr,kp,
    tab,total,layer,a⟩,tre,lay,leaf,d,small,values,by omega,by omega,pool.rd lb (by omega)⟩,
    row,h6,1,0,off,Append.Held.empty pool c0 p1 l0,cache⟩

theorem combine (f : MemFrame m m1 (initial r sp)) (b : MemFrame m1 m2 (area r sp origin)) :
    MemFrame m m2 (allRows r sp origin) := by
  refine f.trans b ?_
  rintro a n ⟨d,e,t,s,a1,a2,a3,rest⟩
  exact ⟨⟨rest.1,rest.2.1,d,e,t,s,a1,a2,a3,trivial⟩,rest⟩

theorem Body.finishRows (c : Body r) (a : Init r) (pr : Params r p) (pc : s.rip=BitVec.ofNat 64 r.header)
    (e : SignF.Space r.v z.sp s.mem)
    (start : StartAt r z s origin dp cap off len (Spec.wotsDigits p md))
    (size : md.length=r.n) (tre : z.tree<2^64) (lay : z.layer<2^32) (leaf : z.kp<2^32)
    (seed : outBytes s.mem (z.sp+r.v.pk) r.n=pk) (sk0 : outBytes s.mem (z.sp+r.v.sk) r.n=sk)
    (budget : off+4*(r.wlen*r.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 r.outer) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (allRows r z.sp off) ∧
      Book r z t.mem dp pk sk ∧ At r z t off r.wlen (Spec.wotsSign p md sk pk z.forW.addr) := by
  obtain ⟨d,b⟩ := pr.digits c.chain.layout size
  refine chain (a.opened pc e start d b tre lay leaf seed sk0) ?_
  rintro t tp ⟨kt,ft,et,w⟩
  refine bind (c.loop (i:=0) pr.fam pr.width budget (r.wlen-1) et tp w (by unfold C.wlen;omega)) ?_
  rintro u up ru ⟨ku,fu,y⟩
  rw [sigEq (md:=md) rfl pr.size] at y
  exact ReachesRet.done up ⟨kt.trans ku,combine ft fu,(et.pass c.layout fu ru).book,y⟩

end SignChain
end HarnessX86.Process
