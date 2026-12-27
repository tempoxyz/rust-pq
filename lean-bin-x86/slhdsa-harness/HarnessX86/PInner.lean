import HarnessX86.PPhase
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

/-- Iterate over a *single* block. The header, payload and suffix are
separate byte strings since a FORS pair can have live data after byte 38. -/
def hashStep (v : List Word) (n : Nat) (hd tail msg : Bytes) (i : Nat) :=
  (hash (compress v (hd ++ Spec.toByte i 4 ++ msg ++ tail))).take n

def walk (v : List Word) (n : Nat) (hd tail msg : Bytes) (i k : Nat) :=
  (List.range k).foldl (fun z j => hashStep v n hd tail z (i+j)) msg

theorem walk_succ (v : List Word) (n : Nat) (hd tail msg : Bytes) (i k : Nat) :
    walk v n hd tail msg i (k+1) =
      hashStep v n hd tail (walk v n hd tail msg i k) (i+k) := by
  simp [walk,List.range_succ,List.foldl_append]

theorem advance (h : Real c) (pc : s.rip=BitVec.ofNat 64 c.inner)
    (e : Safe c s.mem sp) (pre : Fixed c s.mem sp b stop) (keys : Keys c s.mem sp v)
    (a : Active c s sp i b x v) (hi : i<stop) (hs : stop<2^32) :
    ReachesRet image (BitVec.ofNat 64 (if i+1=stop then c.finish else c.inner)) s fun t =>
      MemFrame s.mem t.mem (c.hot sp) ∧ Stamped c sp b t (revBytesNat 4 i) ∧
      ∃ y : Span, Active c t sp (i+1) b y v ∧
        y.value c.n=hashStep v c.n (b.part 0 18) (b.part (22+c.n) (42-c.n)) (x.value c.n) i := by
  refine chain (toRounds h pc e pre keys a (by omega)) ?_
  rintro t tp ⟨t4,f,last,l,al,r⟩
  refine chain (pub h t sp v _ tp t4 (e.hot f) (keys.hot h f) al r) ?_
  rintro u up ⟨u4,g,w,u0,ud,mu⟩
  have sz : 4*(c.n/4)=c.n ∧ 0<c.n/4 ∧ c.n/4≤8 := by rcases h with rfl|rfl|rfl <;> decide
  have size := h.compressor.sizes
  have hi' := h.compressor.place.1
  have acc : c.acc=c.target+256 := rfl
  let vv := W32.feed v (result v (mixIn c.n b x i))
  have eq : u.mem = emit t.mem (sp+c.o) vv (c.n/4) := mu
  have q : MemFrame t.mem u.mem [(sp+c.o,sp+c.o+4*(c.n/4))] := by rw [eq];exact emit_frame _ _ _ _
  have fu : MemFrame s.mem u.mem (c.hot sp) := f.trans q (fun d k hv => ⟨hv,by
    have := hv.2.2.1
    simp;omega⟩)
  have u0' : u.regs 0=BitVec.ofNat 64 (u.mem.readLE (sp+c.o) 4) := by
    rw [eq,u0]
    exact congrArg (BitVec.ofNat 64) (emit_get t.mem (sp+c.o) vv (c.n/4) 0 sz.2.1).symm
  have ud' : u.regs c.lastD=BitVec.ofNat 64 (u.mem.readLE (sp+c.o+4*(c.n/4-1)) 4) := by
    rw [eq,emit_get _ _ _ _ _ (by omega)];exact ud
  have live : c.lastReg ∈ c.rounds.live := by rcases h with rfl|rfl|rfl <;> decide
  refine (upd h u sp i stop b x up u4 u0' ud' ((g _ live).trans last) (Link.emit h l g q)
    (pre.hot h fu) (e.hot fu) w hi hs).mono ?_
  rintro y ⟨active,markT,my⟩
  refine ⟨by rw [my];exact fu,markT,_,active,?_⟩
  change outBytes u.mem (sp+c.o) c.n = (hash (compress v (mixIn c.n b x i))).take c.n
  rw [eq,W32.feed_spec]
  have fbytes := emit_out t.mem (sp+c.o) vv (c.n/4) (by change c.n/4≤8;omega)
  rw [sz.1] at fbytes
  exact fbytes

theorem inner (h : Real c) (e : Safe c s.mem sp) (pre : Fixed c s.mem sp b stop)
    (keys : Keys c s.mem sp v) (hs : stop<2^32) (base rem : Nat) (pos : 0<rem)
    (eq : i+rem=stop) (pc : s.rip=BitVec.ofNat 64 c.inner)
    (a : Active c s sp i b x v) (msg : Bytes) (startAt : Nat) (now : startAt+base=i)
    (val : x.value c.n = walk v c.n (b.part 0 18) (b.part (22+c.n) (42-c.n)) msg startAt base) :
    ReachesRet image (BitVec.ofNat 64 c.finish) s fun t =>
      MemFrame s.mem t.mem (c.hot sp) ∧ Stamped c sp b t (revBytesNat 4 (stop-1)) ∧
      ∃ y : Span, Active c t sp stop b y v ∧
        y.value c.n=walk v c.n (b.part 0 18) (b.part (22+c.n) (42-c.n)) msg startAt (stop-startAt) := by
  induction rem generalizing i base s x with
  | zero => omega
  | succ rem ih =>
    refine chain (advance h pc e pre keys a (by omega) hs) ?_
    rintro t tp ⟨f,tag,y,at',vy⟩
    have nov : y.value c.n=walk v c.n (b.part 0 18) (b.part (22+c.n) (42-c.n)) msg startAt (base+1) := by
      rw [walk_succ,now,← val,vy]
    by_cases he : rem=0
    · have last : i+1=stop := by omega
      rw [ite_eq_left last] at tp
      rw [last] at at'
      exact ReachesRet.done tp ⟨f,by rw [show stop-1=i by omega];exact tag,y,at',
        by rw [show stop-startAt=base+1 by omega];exact nov⟩
    rw [ite_eq_right (by omega)] at tp
    refine (ih (e.hot f) (pre.hot h f) (keys.hot h f) (base+1) (by omega) (by omega)
      tp at' (by omega) nov).mono ?_
    rintro z ⟨g,rest⟩
    exact ⟨f.trans g (fun _ _ out => ⟨out,out⟩),rest⟩

end Sha.Portable
end HarnessX86.Process
