import HarnessX86.JStart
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

theorem Env.stack (e : Env v z origin m) (a : z.sp-120≤x) (b : x+y≤z.sp+v.frame) :
    m.accessible x y true := accessible_mono _ e.wr a (by omega)

theorem Env.pass (e : Env v z origin m) (l : Layout v) (f : MemFrame m m1 (work v z origin)) :
    Env v z origin m1 :=
  ⟨e.toSize,e.lo,e.al,e.out,e.hi,(f.accessible _ _ _).trans e.wr,(f.accessible _ _ _).trans e.writeOut,
    e.fbot,e.ftop,e.hbot,e.htop,(l.data _ _ _ _ e.lo f e.fixed).1,e.room⟩

theorem Env.safe (e : Env v z origin m) :
    z.sp+v.save≤2^47 ∧ Arena.base+origin≤cursor ∧ z.sp≥120 := by
  have := Append.consts
  have := e.room
  have h := e.out
  have := e.hi
  have := e.lo
  unfold J.frame at h;omega

theorem source (e : Env v z origin m) (l : Layout v) (f : MemFrame m m1 (work v z origin)) :
    outBytes m1 (z.sp+v.r) v.n=outBytes m (z.sp+v.r) v.n ∧
    outBytes m1 z.fp z.fl=outBytes m z.fp z.fl ∧ outBytes m1 z.hp z.hl=outBytes m z.hp z.hl := by
  have := Append.consts
  have := e.lo
  have := e.ftop
  have := e.htop
  have := e.safe
  exact ⟨(l.data _ _ _ _ e.lo f e.fixed).2,bytes_frame f _ _ (by simp [work];omega),
    bytes_frame f _ _ (by simp [work];omega)⟩

abbrev Held (v : J) (z : Args) (origin ptr cap off : Nat) (m : Memory) (xs : Bytes) :=
  Append.Held m (z.sp+v.vec) origin 0 ptr cap off xs

abbrev Pending (v : J) (z : Args) (origin ptr cap off : Nat) (m : Memory) (xs : Bytes) (n : Nat) :=
  Append.Pending m (z.sp+v.vec) origin 0 ptr cap off xs n

theorem reserve (l : Layout v) (e : Env v z origin m) (b : Held v z origin ptr cap off m xs)
    (pc : s.rip=0x208a00#64) (args : request v z s xs.length n)
    (need : cap<xs.length+n) (size : 8≤n) (sum : xs.length+n≤50000)
    (r : ret<2^47) (ms : s.mem=m.writeLE (z.sp-8) 8 ret) :
    let next := Append.alloc cap xs.length n
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ saved s t ∧ MemFrame m t.mem (work v z origin) ∧
      Pending v z origin (Arena.base+off) next (off+next) t.mem xs n := by
  intro next
  have lo := e.lo
  have := e.safe
  have := l.dim
  have := Append.consts
  have := e.room
  have := b.start
  have := b.pool.free
  have f : MemFrame m s.mem [(z.sp-8,z.sp)] := by
    rw [ms];exact (memFrame_writeLE' ..).mono (by simp;intros;omega)
  have vs := b.pass f (by simp <;> omega) (fun h => by have := b.range h;simp;omega)
    (b.pool.pass f (by simp <;> omega) (by simp <;> omega))
  refine (Append.resize vs need size (by omega) pc args.1 args.2.1 args.2.2 lo (by omega)
    (by omega) (by rw [f.accessible];exact e.stack (by omega) (by omega))
    (by rw [f.accessible];exact e.stack (by omega) (by unfold J.frame;omega)) r
    (by rw [ms,readLE_writeLE_self];omega)).mono ?_
  rintro t ⟨h,k,ft,pt⟩
  exact ⟨h,k,f.trans ft (by simp [work,Append.grown];intros;omega),pt⟩

theorem start (l : Layout v) (code : Init v) (e : Env v z origin s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 v.entry) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : live v.pre z s) :
    ReachesRet image (BitVec.ofNat 64 v.first) s fun t =>
      t.regs 4=BitVec.ofNat 64 z.sp ∧ live v.pre z t ∧ MemFrame s.mem t.mem (work v z origin) ∧
      Pending v z origin (Arena.base+origin) v.n (origin+v.n) t.mem [] v.n := by
  have := e.safe
  have := l.dim
  have := e.sum
  have := Append.consts
  have := e.lo
  let d := z.sp+v.vec
  let m0 := header s.mem d
  have g : MemFrame s.mem m0 [(d,d+24)] := by
    unfold m0 header
    iterate 3 apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  have hd : z.sp≤d := by unfold d;omega
  have b : Held v z origin 1 0 origin m0 [] := by
    apply Append.Held.empty (pool.pass g (by simp;omega) (by simp;omega))
    all_goals
      change (header s.mem d).readLE _ _=_
      unfold header d
      repeat first | rw [readLE_writeLE_self] | rw [readLE_writeLE_disjoint _ _ (by omega)]
      all_goals decide
  have f := g.mono (rs' := work v z origin) (by simp [work,d];intros;omega)
  refine chain (code s z pc h4 (by omega) e.safe.1 (e.stack (by omega) (by unfold J.frame;omega))) ?_
  rintro t tp ⟨req,sv,mt⟩
  refine (reserve l (e.pass l f) b tp (n:=v.n) req (by simp;omega) (by omega) (by simp;omega)
    l.rets.1 mt).mono ?_
  rintro u ⟨u4,k,fu,p⟩
  rw [show Append.alloc 0 ([] : Bytes).length v.n=v.n by simp [Append.alloc];omega] at p
  exact ⟨u4,(l.keep _ _ (sv.trans k)).2.2 z |>.1 r,f.trans fu (fun _ _ h => ⟨h,h⟩),p⟩

end Serialize
end HarnessX86.Process
