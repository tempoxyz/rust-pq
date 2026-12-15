import HarnessX86.NJoin
import HarnessX86.NRec
import HarnessX86.NBase
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Node
open X (fits)
variable {n : N} {z : Args} {p : Spec.Params} {i j h k a b d sp ret : Nat} {m m1 m2 : Memory}
  {s t u : State} {rs : List (Nat × Nat)}

structure Code (n : N) : Prop where
  layout : Layout n
  enter : Enter n
  exit : Return n
  left : Left n
  right : Right n
  leafStart : First n
  leafEnd : Second n
  combine : Join n
  jump : Jump n
  one : Hash.Code n.one
  pair : Hash.Code n.pair

theorem code16 : Code n16 :=
  ⟨layout16,enter16,ret16,left16,right16,first16,second16,join16,jump16,hash16_code,tree16_code⟩
theorem code24 : Code n24 :=
  ⟨layout24,enter24,ret24,left24,right24,first24,second24,join24,jump24,hash24_code,tree24_code⟩
theorem code32 : Code n32 :=
  ⟨layout32,enter32,ret32,left32,right32,first32,second32,join32,jump32,hash32_code,tree32_code⟩

theorem Code.fork (c : Code n) (fam : p.family = .shake) (w : p.n=n.n)
    (ih : Correct n p h) : Body n p (h+1) := by
  intro z s i e fit hh pc r hdr
  have g := c.layout
  have lo := e.min
  have top := e.hi
  have fr : n.frame=n.tmp+n.n+56 := rfl
  have sub : n.tmp=n.off+64 := rfl
  have size := g.size
  have dest := e.dst
  refine bind (children g c.left c.right ih e pc r fit hh) ?_
  rintro t tp rt ⟨t4,k,ft,left,right⟩
  have fc : MemFrame s.mem t.mem (core n z (h+1)) :=
    ft.mono (by simp [core,both,N.save,N.tmp];intros;omega)
  have et := e.pass (narrow fc) rt
  refine bind (c.combine z t tp t4 k (by omega) top (et.wr (by unfold room;omega) (by omega))) ?_
  rintro u up ru ⟨u4,u7,u6,u2,u1,u8,mu⟩
  obtain ⟨fu,ra⟩ := retMem t.mem (by omega : 8 ≤ z.sp) g.hashes.2.2
  rw [← mu] at fu ra
  have ff := ft.trans fu (rs'' := both n z h) (by simp [both,room];intros;omega)
  have fi := narrow (fc.trans fu (rs'' := core n z (h+1)) (by simp [core,room];intros;omega))
  have eu := e.pass fi (ru.trans rt)
  have adr := (adrs_frame ff (z.sp+n.header) (by simp [both,N.header];omega)).trans hdr
  have a := (bytes_frame fu (z.sp+n.tmp) n.n (by simp <;> omega)).trans left
  have b := (bytes_frame fu (z.sp+n.off) n.n (by simp <;> omega)).trans right
  refine chain (c.pair.call g.pair.1 u z.sp z.dst z.pk (z.sp+n.header) (z.sp+n.tmp) (z.sp+n.off)
    n.joined up u4 u7 u6 u2 u1 (fun _ => u8) ra g.hashes.2.2 lo eu.al eu.top (by omega)
    eu.hashWr eu.out eu.constants eu.pkSlice (eu.slice (by omega) (by unfold N.header;omega))
    (eu.slice (by omega) (by omega)) (eu.slice (by omega) (by omega))) ?_
  rintro y yp ⟨y4,_,fy,val⟩
  refine (c.jump y yp).mono ?_
  rintro v ⟨vr,vm⟩
  unfold Done
  rw [vm]
  refine ⟨by rw [vr,y4],ff.trans fy ?_,?_⟩
  · simp [changed,core,both,room,N.save,N.tmp];intros;omega
  · rw [val,Hash.message,adr,Hash.extra,g.pair.1,g.pair.2,ite_eq_left rfl,(e.same fi).2,a,b]
    simp only [value,Spec.forsNode,Spec.H,fam,w]

/-- Both recursive child calls are justified at smaller height. The tracked
write regions preserve the first node while computing the second one. -/
theorem Code.correct (c : Code n) (fam : p.family = .shake) (w : p.n=n.n) (h : Nat) :
    Correct n p h := by
  induction h with
  | zero => exact wrap c.enter c.exit (leaf c.layout c.leafStart c.leafEnd c.one fam w)
  | succ h ih => exact wrap c.enter c.exit (c.fork fam w ih)

end Node
end HarnessX86.Process
