import HarnessX86.TLayer
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignHT
open Arena
open SignChain (Args)
variable {v : H} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L x y len hp credit first last size basePtr : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {out src n : Nat}

def leafOnly (v : H) (sp : Nat) := [(sp+v.c.leaf,sp+v.c.leaf+8)]

theorem Owned.pass (h : Owned v sp origin credit m xs) (l : Places v) (lo : bssEnd+4096≤sp)
    (f : MemFrame m m1 (leafOnly v sp)) : Owned v sp origin credit m1 xs := by
  obtain ⟨pt,ct,o,b,k⟩ := h
  obtain ⟨vec,cache⟩ := l.leaf sp
  have := Append.consts
  refine ⟨pt,ct,o,b.pass f vec (fun pos=>?_) (b.pool.pass f (by simp [leafOnly];omega)
    (by simp [leafOnly];omega)),fun eq => (f.readLE _ _ cache).trans (k eq)⟩
  have := b.range pos
  have := b.vec.fits
  simp [leafOnly];omega

theorem Engine.step (c : Engine v) (pr : Verify.Profile v.s.v p) (live : Live z p)
    (e : Meta v z.sp out p pk sk s.mem) (pc : s.rip=BitVec.ofNat 64 v.c.beginLayer)
    (inp : SignChain.In v.c z s xs.length) (msg : outBytes s.mem (z.sp+v.msg) v.n=md)
    (vec : Owned v z.sp origin credit s.mem xs)
    (budget : origin+credit+16000+4*(xs.length+p.xmssSigBytes)≤limit) :
    ReachesRet image (BitVec.ofNat 64 (if z.layer+1=p.d then v.done else v.c.beginLayer)) s fun t =>
      t.regs 3=s.regs 3 ∧ MemFrame s.mem t.mem (changes v z.sp origin) ∧
      let output := xs++signed z p md sk pk
      SignChain.In v.c (next z p.hp) t output.length ∧ t.regs v.old=BitVec.ofNat 64 output.length ∧
      (v.n=32 → t.regs 5=BitVec.ofNat 64 out) ∧ Owned v z.sp origin (credit+16000) t.mem output ∧
      (z.layer+1<p.d → outBytes t.mem (z.sp+v.msg) v.n=node z p md sk pk) := by
  refine bind (c.layer pr live e pc inp msg vec budget) ?_
  rintro t tp rt ⟨regs,t3,ar,old,ft,dg,b⟩
  have h := e.pass c.places ft rt
  refine (c.advance t z _ p.d p.hp _ out tp regs ar old
    live.hi pr.valid.d_le live.tree pr.valid.hp_pos pr.valid.hp_le e.space.hi
    (h.space.wr (by omega) (by omega)) h.mask h.shift h.depth h.output).mono ?_
  rintro u ⟨call,u3,ul,op,mu⟩
  have fu : MemFrame t.mem u.mem (leafOnly v z.sp) := by
    rw [mu,cacheLeaf];split
    · exact memFrame_writeLE' ..
    · exact MemFrame.refl _ _
  have f := ft.trans fu (rs'' := changes v z.sp origin) (fun _ _ o => ⟨o,o.2.2.2.1,trivial⟩)
  dsimp only
  rw [List.length_append,signedSize c.toCode pr]
  refine ⟨u3.trans t3,f,call,ul,op,b.pass c.places e.space.lo fu,?_⟩
  intro less
  rw [bytes_frame fu _ _ (c.places.root z.sp origin e.space.lo).2,dg,value,ite_eq_right (by omega)]

end SignHT
end HarnessX86.Process
