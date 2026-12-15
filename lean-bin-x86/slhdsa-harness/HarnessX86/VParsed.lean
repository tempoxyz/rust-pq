import HarnessX86.VDecode
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Verify
open Arena
variable {v : V} {s t u : State} {m m1 m2 : Memory} {sp i j a n k T L off x y ptr d ret : Nat}
  {p : Spec.Params} {md pk sig msg ctx dg : Bytes} {rs : List (Nat × Nat)}

variable {par : Nat}

/-- Exact pre-state at the instruction just after the H_msg call. -/
structure Hashed (v : V) (p : Spec.Params) (s : State) (sp par ptr : Nat) : Prop where
  stack : s.regs 4 = BitVec.ofNat 64 (sp-16)
  values : initially v s par p.xmssSigBytes p.forsSigBytes p.a
  parTop : par+20 ≤ 2^47
  rd : s.mem.accessible (par+16) 4 false
  total : s.mem.readLE (par+16) 4 = p.h
  data : ParamsOnStack v s sp p.hp p.k p.d p.sigBytes
  src : s.mem.readLE (sp+v.ho+8) 8 = ptr
  len : s.mem.readLE (sp+v.ho+16) 8 = p.m

theorem Decode.read (c : Decode v p) (e : Area v sp s.mem) (pool : Pool s.mem off)
    (pc : s.rip = BitVec.ofNat 64 v.hm) (h : Hashed v p s sp par ptr) (d : Digest p ptr off)
    (value : outBytes s.mem ptr p.m = dg) :
    ReachesRet image (BitVec.ofNat 64 v.form) s fun t =>
      Prepared v p t sp ptr (Spec.digestTree p dg) (Spec.digestLeaf p dg) ∧
      outBytes t.mem ptr p.m = dg ∧ root v t.mem sp = root v s.mem sp ∧
      Pool t.mem off ∧ MemFrame s.mem t.mem (internal v sp) := by
  have pr := c.pr
  have lo := e.lo
  have top := e.hi
  obtain ⟨_,_,bot,inp,hi⟩ := Verify.bot
  have b := d.small
  have hp := pr.valid.hp_le
  have wr := e.wr (a:=sp) (n:=v.frame) (by omega) (by omega)
  refine chain (c.parse s sp ptr par p.xmssSigBytes p.forsSigBytes pc h.stack h.values (by omega)
    top wr h.parTop h.rd h.total h.data.height (lowWord h.data.height (by omega)) h.data.trees
    h.src h.len (by omega) (pool.rd d.base (by omega))) ?_
  rintro t tp ⟨t4,t8,w,kh,km,mt⟩
  obtain ⟨ft,fp,k32,o1,o2,o3,o4,oroot,sub,inc⟩ := c.cuts s.mem sp ptr p.mdBytes (by omega) pr.cut.2.2
  rw [← mt] at ft fp k32
  have height := (ft.readLE _ _ o1).trans h.data.height
  have bytes : p.leafBytes ≤ 8 := by rw [Spec.Params.leafBytes,pr.hg];omega
  refine chain (c.leaf t sp p.xmssSigBytes p.forsSigBytes p.a p.mdBytes _ _ p.hp tp t4 t8 w kh km height top
    ((ft.accessible _ _ _).trans wr) hp pr.valid.hp_pos
    (Nat.lt_of_lt_of_le (fieldLt _ _ _) (Nat.pow_le_pow_right (by decide : 0<256) bytes))) ?_
  rintro u up ⟨u4,r,ua,ku,mu⟩
  have msk := c.masks
  obtain ⟨mask,sh,fu⟩ := masked msk hp mu
  obtain ⟨s1,s2,s3,s4,sroot,sptr,s32⟩ := msk.2.2 sp
  have ff := ft.trans fu (rs'' := internal v sp) (by
    have := msk.2.1
    intro a n o
    exact ⟨inc a n o,by simp [internal] at o;simp [Verify.masks];omega⟩)
  have pt := pool.pass ft (sub _ _ (by omega)) (sub _ _ (by omega))
  have pu := pt.pass fu (by simp [Verify.masks];omega) (by simp [Verify.masks];omega)
  refine ReachesRet.done up ⟨⟨up,u4,?_,ua,?_,(fu.readLE _ _ sptr).trans fp,⟨(fu.readLE _ _ s1).trans height,
    (fu.readLE _ _ s2).trans ((ft.readLE _ _ o2).trans h.data.trees),
    (fu.readLE _ _ s3).trans ((ft.readLE _ _ o4).trans h.data.levels),
    (fu.readLE _ _ s4).trans ((ft.readLE _ _ o3).trans h.data.len)⟩,mask,sh⟩,?_,
    (rootEq v sp fu sroot).trans (rootEq v sp ft oroot),pu,ff⟩
  · rw [← value,raw_tree pr,raw_leaf pr];exact r
  · unfold mdSize;split
    next h32 => exact (fu.readLE _ _ (s32 h32)).trans (k32 h32)
    next hn => exact ku hn
  · rw [bytes_frame fu _ _ (by simp [Verify.masks];omega),bytes_frame ft _ _ (sub _ _ (by omega)),value]

end Verify
end HarnessX86.Process
