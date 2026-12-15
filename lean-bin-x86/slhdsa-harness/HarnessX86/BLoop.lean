import HarnessX86.BAppend
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

theorem digitsLen (md : Bytes) (a n : Nat) : (Spec.base2b md a n).length = n := by
  suffices ∀ j b x, (Spec.base2bGo md a n j b x).length = n from this 0 0 0
  induction n with
  | zero => intros; rfl
  | succ n ih => intros;rw [Spec.base2bGo,List.length_cons,ih]

theorem digitsBound (md : Bytes) (a n : Nat) : ∀ i ∈ Spec.base2b md a n, i < 2^a := by
  suffices ∀ j b x, ∀ i ∈ Spec.base2bGo md a n j b x, i < 2^a from this 0 0 0
  induction n with
  | zero => simp [Spec.base2bGo]
  | succ n ih =>
    intro j b x i h
    rw [Spec.base2bGo,List.mem_cons] at h
    rcases h with rfl|h
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ h

theorem Code.loop (c : Code q) (n : Nat) (h : StateAt q z s md origin j b x ds)
    (left : ds.length + n = z.k) (pos : 0 < n) (eq : 8*j = ds.length*z.a+b) (bb : b < 8)
    (pc : s.rip = BitVec.ofNat 64 q.head) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      (∃ j' b' x', StateAt q z t md origin j' b' x' (ds ++ Spec.base2bGo md z.a n j b x)) ∧
      MemFrame s.mem t.mem (area q z.sp origin) := by
  induction n generalizing s j b x ds with
  | zero => omega
  | succ n ih =>
    obtain ⟨p,k,off,w,v,e⟩ := h
    have lt : ds.length < z.k := by omega
    let d := Spec.base2bFill md z.a j b x
    refine chain (fill c.sel c.get e.toBounds lt x eq bb pc w) ?_
    rintro t tp ⟨w',mt,lo,ub,eq'⟩
    refine chain (c.append (s:=t) (md:=md) (off:=off) (origin:=origin) (cap:=k) (ds:=ds) (x:=d.2.2)
      (by rw [mt];exact e) (by rw [mt];exact v) tp w' lo ub lt) ?_
    rintro u up ⟨h',fu⟩
    rw [mt] at fu
    let ys := ds++[slice d.2.2 d.2.1 z.a]
    have yl : ys.length = ds.length+1 := by simp [ys]
    have step : ds ++ Spec.base2bGo md z.a (n+1) j b x =
        ys ++ Spec.base2bGo md z.a n d.1 (d.2.1-z.a) d.2.2 := by
      simp only [Spec.base2bGo,ys,List.append_assoc,List.cons_append,List.nil_append,d,slice]
    rw [step]
    by_cases last : n=0
    · subst n
      rw [ite_eq_left (by omega : ds.length+1=z.k)] at up
      rw [Spec.base2bGo,List.append_nil]
      exact ReachesRet.done up ⟨⟨_,_,_,h'⟩,fu⟩
    · rw [ite_eq_right (by omega : ds.length+1≠z.k)] at up
      refine (ih (ds:=ys) h' (by omega) (by omega) ?_ (by omega) up).mono ?_
      · change 8*d.1 = ds.length*z.a + d.2.1 at eq'
        change z.a ≤ d.2.1 at lo
        rw [yl,Nat.add_mul,Nat.one_mul,eq',Nat.add_assoc,Nat.add_sub_of_le lo]
      rintro g ⟨wg,fg⟩
      exact ⟨wg,fu.trans fg (fun _ _ o => ⟨o,o⟩)⟩

structure Initial (q : Site) (z : Args) (s : State) : Prop where
  pc : s.rip = BitVec.ofNat 64 q.head
  regs : Head q z s 0 0 0 0 4
  cap : s.mem.readLE (z.sp+q.d) 8 = 0
  ptr : s.mem.readLE (z.sp+q.d+8) 8 = 4
  len : s.mem.readLE (z.sp+q.d+16) 8 = 0

theorem Code.correct (c : Code q) (h : Live q z s.mem md origin origin)
    (budget : origin+3072 ≤ limit) (start : Initial q z s) :
    ReachesRet image (BitVec.ofNat 64 q.done) s fun t =>
      (∃ ptr cap off, (∃ j b x, Head q z t z.k j b x ptr) ∧
        Storage q z t.mem origin ptr cap off (Spec.base2b md z.a z.k) ∧
        Live q z t.mem md origin off ∧ off ≤ origin+1536) ∧
      MemFrame s.mem t.mem (area q z.sp origin) := by
  have ini : StateAt q z s md origin 0 0 0 [] :=
    ⟨4,0,origin,start.regs,⟨⟨start.cap,start.ptr,start.len,by simp [Values],by decide,by decide,by omega⟩,
      ⟨budget,by omega,by omega,by omega,by decide⟩⟩,h⟩
  refine (c.loop z.k ini (by simp) h.valid.k.1 (by simp) (by decide) start.pc).mono ?_
  rintro t ⟨⟨j,b,x,p,k,o,w,v,u⟩,f⟩
  change Head q z t (Spec.base2b md z.a z.k).length j b (x%2^32) p at w
  rw [digitsLen] at w
  have x1 := v.reserve.hi
  have x2 := v.reserve.capped
  exact ⟨⟨p,k,o,⟨_,_,_,w⟩,v,u,by omega⟩,f⟩

end BaseB
end HarnessX86.Process
