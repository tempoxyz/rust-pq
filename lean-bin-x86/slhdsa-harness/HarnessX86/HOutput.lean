import HarnessX86.HAbsorb
import HarnessX86.HClone
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}
open Arena
variable {p : Nat} {bs : Bytes}

def writes (sp d off n : Nat) :=
  [(sp-296,sp+488),(d,d+24),(Arena.base+off,Arena.base+off+n),(cursor,cursor+8)]

structure Result (s t : State) (sp d off n : Nat) (data : Bytes) : Prop where
  stack : t.regs 4 = BitVec.ofNat 64 (sp+496)
  regs : saved s t
  pool : Pool t.mem (off+n)
  vec : Vec t.mem d (Arena.base+off) n (off+n) data
  changes : MemFrame s.mem t.mem (writes sp d off n)

theorem Back.output (b : Back z) (s t : State) (sp d off n ret : Nat) (bs : Bytes)
    (e : Space s.mem sp) (g : Shared s.mem off)
    (pc : t.rip = BitVec.ofNat 64 z.alloc) (tr : t.mem.regions = s.mem.regions)
    (input : Absorbed s t sp d n bs)
    (away : sp+504 ≤ d) (top : d+24 ≤ 2^47) (dw : s.mem.accessible d 24 true)
    (np : 0 < n) (bound : off+n ≤ limit) (hr : ret < 2^47) (ra : s.mem.readLE (sp+488) 8 = ret) :
    ReachesRet image (BitVec.ofNat 64 ret) t fun u => Result s u sp d off n (Spec.shake256 bs n) := by
  have lo := e.lo
  have hi := e.hi
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 ≤ bssEnd := by decide
  have got : 0x200000+0x27db0 ≤ Arena.base := by decide
  have ft := input.changes
  have et := e.pass ft
  have gt := g.pass ft tr (by simp [frame];omega) (by simp [frame];omega)
  refine bind (b.obtainBytes t sp off n et gt pc input.stack input.size np bound) ?_
  rintro u up ru ⟨u4,u3,u14,pu,fu⟩
  have eu := et.pass fu
  have gu := gt.advance fu ru (by simp [fresh];omega) pu
  refine bind (b.duplicate u sp d n (Arena.base+off) eu gu.const.copy up u4 u3 u14
    (by rw [fu.accessible,ft.accessible];exact dw)
    ((fu.readLE _ _ (by simp [fresh];omega)).trans input.header)
    away top (by omega) (by omega)) ?_
  rintro v vp rv ⟨v4,v3,v14,v15,fv,hv,sv⟩
  have ev := eu.pass fv
  have gv := gu.pass fv rv (by simp [tmp];omega) (by simp [tmp];omega)
  rw [sponge_frame fu _ (by simp [fresh];omega),input.feed] at sv
  have pos : v.mem.readLE (sp+232+200) 8 < 136 := by
    have same := congrArg Prod.snd sv
    change v.mem.readLE (sp+232+200) 8 = _ at same
    rw [same,← input.feed];exact input.pos
  refine bind (b.digest v sp (Arena.base+off) n ev gv.const vp v4 v3 v14 v15
    (by omega) (gv.pool.wr (by omega) (by omega)) pos) ?_
  rintro w wp rw0 ⟨w4,fw,data⟩
  have ew := ev.pass fw
  have gw := gv.pass fw rw0 (by simp [hashWrites];omega) (by simp [hashWrites];omega)
  have heads := hv.pass fw (by simp [hashWrites];omega)
  have f1 := fu.trans fv (rs'' := [(sp-8,sp),(cursor,cursor+8),(Arena.base+off,Arena.base+off+n),
    (sp+232,sp+440),(d,d+24)]) (by simp [fresh,tmp];intros;omega)
  have f2 := f1.trans fw (rs'' := [(sp-296,sp+440),(cursor,cursor+8),(Arena.base+off,Arena.base+off+n),
    (d,d+24)]) (by simp [hashWrites];intros;omega)
  have f := ft.trans f2 (rs'' := writes sp d off n) (by simp [frame,writes];intros;omega)
  refine (b.ret s w sp ret wp w4 hi hr (ew.wr (by omega) (by omega))
    (input.slotsOK.frame f2 (by simp [pushes];omega)) ((f.readLE _ _ (by simp [writes];omega)).trans ra)).mono ?_
  rintro j ⟨j4,sj,mj⟩
  refine ⟨j4,sj,by rw [mj];exact gw.pool,?_,by rw [mj];exact f⟩
  rw [mj]
  rw [sv] at data
  exact ⟨heads.cap,heads.ptr,by rw [heads.len,Spec.shake256_length],
    by rw [Spec.shake256_length];exact data,by simp,by omega,fun _ => by omega⟩

end HMsg
end HarnessX86.Process
