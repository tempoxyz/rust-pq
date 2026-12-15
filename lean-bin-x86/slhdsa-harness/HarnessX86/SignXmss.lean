import HarnessX86.MResult
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

structure Signer (w : M) : Prop extends Code w where
  protect : Only w

theorem signer16 : Signer m16 := ⟨code16,only16⟩
theorem signer24 : Signer m24 := ⟨code24,only24⟩
theorem signer32 : Signer m32 := ⟨code32,only32⟩

/-- Algorithm 10 from the call to wots_digits through the last vector
extension. It is the same heap allocation that passes between the two
loops, including when the path forces a capacity increase. -/
theorem Signer.correct (c : Signer w) (pr : SignChain.Params w.c p)
    (e : SignF.Space w.v z.sp s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 w.c.beginLayer) (inp : SignChain.In w.c z s len)
    (hi : len<2^47) (msg : outBytes s.mem (z.sp+w.c.msg) w.n=md)
    (tre : z.tree<2^64) (lay : z.layer<2^32) (leaf : z.kp<2^p.hp)
    (seed : outBytes s.mem (z.sp+w.v.pk) w.n=pk) (sk0 : outBytes s.mem (z.sp+w.v.sk) w.n=sk)
    (bits : 0<p.hp ∧ p.hp≤9) (height : s.mem.readLE (z.sp+w.v.hp) 8=p.hp)
    (budget : origin+12800 ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 w.stop) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (changes w z.sp origin) ∧
      Result w z t origin len p.hp (sig z p md sk pk) := by
  have sz := size c.toCode pr bits.2
  have sl : p.xmssSigBytes=(w.c.wlen+p.hp)*w.n := by rw [Spec.Params.xmssSigBytes,pr.width,pr.size]
  have small : w.c.wlen*w.c.n≤p.xmssSigBytes := by
    rw [sl];exact Nat.mul_le_mul_right _ (by omega)
  have kp := Nat.lt_of_lt_of_le leaf (Nat.pow_le_pow_right (by decide : 0<2) (by omega : p.hp≤32))
  refine bind (c.wots.correct pr e pool pc inp hi msg tre lay kp seed sk0 (by omega)) ?_
  rintro t tp rt ⟨kt,ft,hm,ly,k0,first,low,high,a⟩
  have et := afterWots e c.protect ft rt tre lay leaf seed sk0 bits height ly k0
  refine bind (fromWots c.start et tp a) ?_
  rintro u up ru ⟨u3,fu,au⟩
  have eu := et.pass c.layout fu ru
  have init : At w z u first 0 (block z p md sk pk 0) := by
    simp only [block,auth,List.range_zero,List.flatMap_nil,List.append_nil];exact au
  refine bind (c.path pr (by omega) (p.hp-1) eu up init (by omega)) ?_
  rintro a ap ra ⟨a3,fa,regs,ptr,cap,off,h,rp⟩
  have all := fu.trans fa (rs'' := area w z.sp first) (fun _ _ o=>⟨o,o⟩)
  have endEnv := eu.pass c.layout fa ra
  have val : (Spec.xmssSign p md sk z.kp pk (ad z)).length=p.xmssSigBytes := lengthSig pr
  have := h.vec.fits
  have := h.bound
  have := h.start
  have pos : 0<cap := by omega
  have := h.vec.prior pos
  have := h.first pos
  exact ReachesRet.done ap ⟨a3.trans (u3.trans kt.1),combine ft all low,regs,endEnv.book.layer,
    endEnv.book.leaf,fun eq => (all.readLE _ _ ((c.protect _ first e.lo).2.2.2 eq)).trans (hm eq),
    ptr,off,h.pool,by omega,by omega,by omega,by unfold sig;omega,rp,h.vec.value⟩

end SignTree
end HarnessX86.Process
