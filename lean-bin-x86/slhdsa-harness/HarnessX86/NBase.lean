import HarnessX86.NSecret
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

theorem leaf (g : Layout n) (build : First n) (finish : Second n) (hash : Hash.Code n.one)
    (fam : p.family = .shake) (w : p.n=n.n) : Body n p 0 := by
  intro z s i e fit _ pc r hdr
  have lo := e.min
  have top := e.hi
  have fr : n.frame=n.tmp+n.n+56 := rfl
  have sub : n.tmp=n.off+64 := rfl
  have size := g.size
  have dest := e.dst
  refine bind (derived g build hash fam w e fit pc r) ?_
  rintro t tp rt ⟨t4,k,t12,ft,key⟩
  have et := e.pass (narrow (localCore (z:=z) ft)) rt
  refine bind (finish z t tp t4 k t12 (by omega) top (et.wr (by unfold room;omega) (by omega))) ?_
  rintro u up ru ⟨u4,u7,u6,u2,u1,mu⟩
  obtain ⟨fu,ra⟩ := retMem t.mem (by omega : 8 ≤ z.sp) g.hashes.2.1
  rw [← mu] at fu ra
  have ff := ft.trans fu (rs'' := localWrites n z.sp) (by simp [localWrites];intros;omega)
  have fc := localCore (z:=z) (h:=0) ff
  have eu := e.pass (narrow fc) (ru.trans rt)
  have a := (adrs_frame ff (z.sp+n.header) (by simp [localWrites,N.header];omega)).trans hdr
  have b := (bytes_frame fu (z.sp+n.tmp) n.n (by simp <;> omega)).trans key
  have tmp := eu.slice (a:=z.sp+n.tmp) (k:=n.n) (by omega) (by omega)
  refine (hash.call g.one.1 u z.sp z.dst z.pk (z.sp+n.header) (z.sp+n.tmp) (z.sp+n.tmp)
    n.ep up u4 u7 u6 u2 u1 (by rw [g.one.2];simp) ra g.hashes.2.1 lo eu.al eu.top (by omega)
    eu.hashWr eu.out eu.constants eu.pkSlice (eu.slice (by omega) (by unfold N.header;omega)) tmp tmp).mono ?_
  rintro y ⟨y4,_,fy,val⟩
  refine ⟨y4,fc.trans fy (by simp [core,changed,room];intros;omega),?_⟩
  rw [val,Hash.message,a,Hash.extra,g.one.1,g.one.2,ite_eq_right (by decide : false≠true),
    (e.same (narrow fc)).2,b,value,Spec.forsNode]
  simp only [Spec.F,fam,w]

end Node
end HarnessX86.Process
