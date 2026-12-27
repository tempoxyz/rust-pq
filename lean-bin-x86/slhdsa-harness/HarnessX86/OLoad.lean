import HarnessX86.OSource
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Tail
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Buffer
variable {q : Kind} {z : Job} {t0 : State} {extra pos : Nat}

theorem record (h : Real q) (e : Space q z s.mem) (b : data q z s.mem ptr cap off [] z.rem)
    (nz : 0<z.rem) (bk : Track q z t0 s.mem) (slot : secondMem q z s.mem ptr)
    (pc : s.rip=BitVec.ofNat 64 q.rc) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : secondRegs q z t0 s ptr) (val : outBytes s.mem ptr z.rem=xs) :
    ReachesRet image (BitVec.ofNat 64 q.cmp1) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ checked q z t0 t xs := by
  have l := shape h
  have lo := e.lo
  have fit : z.rem≤cap := by simpa using b.fits
  have right := b.range (by omega)
  have sz : xs.length=z.rem := by rw [← val,out_len]
  obtain ⟨bot,edge,_,_⟩ := Buffer.floor
  have ds := (e.place l).1
  refine ((requests h).2.2 s t0 z ptr cap pc h4 r bk.src slot bk.bk b.vec.head
    (remSmall h e) e.hi (e.wr (by omega) (by omega))).mono ?_
  rintro u ⟨v,h0,mu⟩
  have f : MemFrame s.mem u.mem [(q.d z+16,q.d z+24)] := by rw [mu];exact memFrame_writeLE' ..
  have g : MemFrame s.mem u.mem (side q z) := f.mono (by simp [side];intros;omega)
  have stat := bk.pass h e g
  refine ⟨sideWide h g,stat.bk,stat.sum,ptr,cap,off,
    ⟨⟨(f.readLE _ _ (by simp)).trans b.vec.head,(f.readLE _ _ (by simp)).trans b.vec.pointer,
      ?_,?_,by omega,b.vec.addr,b.vec.prior⟩,b.pool.pass f ?_ ?_,b.start,b.first,by omega,?_,b.cost⟩,
    h0,by rw [sz];exact v⟩
  · rw [mu,sz,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [sz,bytes_frame f _ _ (by simp;omega),val]
  · simp;omega
  · simp;omega
  · simpa [sz] using b.size

theorem nonempty (h : Real q) (e : Space q z s.mem) (b : data q z s.mem 1 0 z.origin [] 0)
    (bk : backup q z t0 s.mem) (sum : tally q z s.mem z.used) (p : srcSlot q z s.mem)
    (pc : s.rip=BitVec.ofNat 64 q.copy) (reg : front q z t0 s) (nz : 0<z.rem) :
    ReachesRet image (BitVec.ofNat 64 q.cmp1) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ checked q z t0 t (suffix z s.mem) := by
  have l := shape h
  have lo := e.lo
  have hi := e.hi
  obtain ⟨bot,ce,_,edge⟩ := Buffer.floor
  refine chain (reserveSource h e b bk sum p pc reg nz) ?_
  rintro t tp ⟨t4,gt,bt,ft,ptr,cap,off,v⟩
  have et := e.pass ft
  refine chain ((requests h).2.1 t t0 z ptr tp t4 gt bt.src v.vec.pointer v.vec.len v.vec.addr
    (by omega) hi (et.wr (by omega) (by omega)) v.pool.got) ?_
  rintro u up ⟨u4,u7,u6,u2,ru,mu⟩
  let a := {t with mem:=secondM q z t.mem ptr}
  obtain ⟨fa,ba,sa,va⟩ := second_ok h et v bt
  have ea := et.pass fa
  refine chain (transfer (s:=a) h ea va nz up u4 u7 u6 u2 mu) ?_
  rintro w wp ⟨w4,gw,fw,out⟩
  obtain ⟨side0,vw,bw,sw⟩ := closeData h ea va nz ba sa fw
  have f0 := ft.trans fa (rs'':=footprint q z) (fun _ _ t => ⟨t,t⟩)
  have f := f0.trans (sideWide h side0) (rs'':=footprint q z) (fun _ _ t => ⟨t,t⟩)
  have src : suffix z a.mem=suffix z s.mem := e.out h f0
  refine (record h (e.pass f) vw nz bw sw wp w4 (ru.pass gw) (out.trans src)).mono ?_
  rintro y ⟨fy,cy⟩
  exact ⟨f.trans fy (fun _ _ t => ⟨t,t⟩),cy⟩

theorem load (h : Real q) (e : Space q z s.mem) (r : enter q z s) (pool : Pool s.mem z.origin)
    (pc : s.rip=BitVec.ofNat 64 q.body) :
    ReachesRet image (BitVec.ofNat 64 (q.cmp z)) s fun t =>
      MemFrame s.mem t.mem (footprint q z) ∧ checked q z s t (suffix z s.mem) := by
  refine chain ((heads h).1 s z pc r e.countOk e.numbers.2.1 e.hi (e.wr (by omega) (by omega))) ?_
  rintro t tp ⟨rt,mt⟩
  have a := init_ok h e r pool
  dsimp only at a
  rw [← mt] at a
  obtain ⟨f,bk,su,p,b⟩ := a
  have k : ReachesRet image (BitVec.ofNat 64 (q.cmp z)) t fun u =>
      MemFrame t.mem u.mem (footprint q z) ∧ checked q z s u (suffix z t.mem) := by
    unfold Kind.cmp
    unfold Kind.head at tp
    by_cases eq : z.rem=0
    · rw [ite_eq_left eq] at tp ⊢
      exact emptySuffix h (e.pass f) tp rt bk su b eq
    · rw [ite_eq_right eq] at tp ⊢
      exact nonempty h (e.pass f) b bk su p tp rt (by omega)
  refine k.mono ?_
  rintro u ⟨fu,cu⟩
  rw [e.out h f] at cu
  exact ⟨f.trans fu (fun _ _ v => ⟨v,v⟩),cu⟩

end Sha.Tail
end HarnessX86.Process
