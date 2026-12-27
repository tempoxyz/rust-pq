import HarnessX86.HTriple
import HarnessX86.HAllocate
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}

def message (m : Memory) (r seed root n a len : Nat) :=
  three m r seed root n ++ outBytes m a len

structure Absorbed (s t : State) (sp d n : Nat) (bs : Bytes) : Prop where
  stack : t.regs 4 = BitVec.ofNat 64 sp
  header : t.mem.readLE sp 8 = d
  size : t.mem.readLE (sp+8) 8 = n
  slotsOK : slots s t.mem (sp+440) pushes
  pos : t.mem.readLE (sp+16+200) 8 < 136
  feed : sponge t.mem (sp+16) = bs.foldl Spec.Keccak.feed Spec.Keccak.initial
  changes : MemFrame s.mem t.mem (frame sp)

theorem Front.absorb (c : Front z) (s : State) (sp d n r seed root a len : Nat)
    (e : Space s.mem sp) (const : Tables s.mem)
    (x : Slice s.mem sp r z.n) (y : Slice s.mem sp seed z.n)
    (w : Slice s.mem sp root z.n) (h : Slice s.mem sp a len)
    (pc : s.rip = BitVec.ofNat 64 z.pc) (r4 : s.regs 4 = BitVec.ofNat 64 (sp+488))
    (r7 : s.regs 7 = BitVec.ofNat 64 d) (r6 : s.regs 6 = BitVec.ofNat 64 n)
    (r2 : s.regs 2 = BitVec.ofNat 64 r) (r1 : s.regs 1 = BitVec.ofNat 64 seed)
    (r8 : s.regs 8 = BitVec.ofNat 64 root) (r9 : s.regs 9 = BitVec.ofNat 64 a)
    (ml : s.mem.readLE (sp+496) 8 = len)
    (hl : 0 < len) (mlim : len < 2^47) (hd : d < 2^47) (hn : n < 2^47) :
    ReachesRet image (BitVec.ofNat 64 z.alloc) s fun t =>
      Absorbed s t sp d n (message s.mem r seed root z.n a len) := by
  have hi := e.hi
  have lo := e.lo
  have endlo : 0x230000 < bssEnd := by decide
  have size := c.small.2
  refine bind (c.entry s sp d n pc r4 r7 r6 hd hn e.al hi (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨t4,t5,t13,t12,t15,t0,t3,mt⟩
  obtain ⟨ft,st,dt,nt,it,pt⟩ := startOK s sp d n hd hn mt
  refine bind (c.triple t sp r seed root (e.pass ft) (x.pass ft) (y.pass ft) (w.pass ft) tp t4
    (t5.trans r2) (t13.trans r1) (t12.trans r8) t0 t3 pt) ?_
  rintro u up ru ⟨u4,u15,u0,fu,pu,eu⟩
  have fut := ft.trans fu (rs'' := frame sp) (by simp [spongeOnly,frame];intros;omega)
  refine chain (c.msg u sp len up u4 hi ((e.pass fut).wr (by omega) (by omega))
    ((fut.readLE _ _ (by simp [frame] <;> omega)).trans ml) hl mlim) ?_
  rintro v vp ⟨v4,v15,v0,v12,v14,v3,mv⟩
  have fv : MemFrame s.mem v.mem (frame sp) := by rw [mv];exact fut
  have g := const.frame fv (by rw [mv,ru,rt]) (by simp [frame] <;> omega)
  have outside := h.outside
  have hva : Outside a len (rateAreas sp 16) := by
    simp [frame] at outside; simp [rateAreas];omega
  refine ((c.stream len).run v sp a hl vp (v4.trans u4) (v15.trans (u15.trans (t15.trans r9))) v12 v14
    (fun _ => v3) (by change v.regs 0 = BitVec.ofNat 64 (v.mem.readLE (sp+16+200) 8);rw [mv,pu,v0,u0])
    (by change v.mem.readLE (sp+16+200) 8 < 136;rw [mv,pu];omega) (by omega) (by change sp+16+208 ≤ _;omega)
    h.top hva ((e.pass fv).wr (by omega) (by change sp-248+(248+16+208) ≤ _;omega))
    (h.pass fv).read g).mono ?_
  rintro j ⟨kj,fj,pj,ej⟩
  change MemFrame v.mem j.mem (rateAreas sp 16) at fj
  have late := fu.trans (mv ▸ fj : MemFrame u.mem j.mem (rateAreas sp 16))
    (rs'' := rateAreas sp 16) (by simp [rateAreas,spongeOnly];intros;omega)
  refine ⟨(kj 4 (by decide) (by simp)).trans (v4.trans u4),
    (late.readLE _ _ (by simp [rateAreas] <;> omega)).trans dt,
    (late.readLE _ _ (by simp [rateAreas] <;> omega)).trans nt,
    st.frame late (by simp [rateAreas,pushes] <;> omega),pj,?_,
    ft.trans late (by simp [frame,rateAreas];intros;omega)⟩
  change sponge j.mem (sp+16) = (outBytes v.mem a len).foldl Spec.Keccak.feed (sponge v.mem (sp+16)) at ej
  rw [ej,bytes_frame fv _ _ outside,mv,eu,it,message,three,three,
    bytes_frame ft _ _ x.outside,bytes_frame ft _ _ y.outside,bytes_frame ft _ _ w.outside]
  simp only [List.foldl_append]

end HMsg
end HarnessX86.Process
