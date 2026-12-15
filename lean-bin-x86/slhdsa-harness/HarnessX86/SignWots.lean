import HarnessX86.COpen
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignChain
open Janus.Arm64 (revBytesNat)
open Arena
variable {r : C} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}
variable {ds : List Nat}

def changes (r : C) (sp origin : Nat) :=
  (sp+r.amount,sp+r.amount+8) :: (sp+r.delta,sp+r.delta+24) :: allRows r sp origin

structure Signer (r : C) : Prop where
  digits : Digit r
  start : Init r
  body : Body r
  amount : r.n=32 → r.amount+8≤r.delta
  preserve : ∀ sp origin, bssEnd+4096≤sp → r.n=32 → Outside (sp+r.amount) 8 (allRows r sp origin)

macro "sc_len" : tactic => `(tactic| (
  intro sp origin lo n
  have := Append.consts.2.2.1
  simp at n <;> simp [allRows,area,one,work,scratch,ab,C.amount] <;> omega))

theorem signer16 : Signer c16 :=
  ⟨digit16,initChain16,body16,by decide,by sc_len⟩
theorem signer24 : Signer c24 :=
  ⟨digit24,initChain24,body24,by decide,by sc_len⟩
theorem signer32 : Signer c32 :=
  ⟨digit32,initChain32,body32,by decide,by sc_len⟩

theorem joinFrames (f : MemFrame m m1 (beginAreas r sp origin))
    (b : MemFrame m1 m2 (allRows r sp off)) (a : origin ≤ off) :
    MemFrame m m2 (changes r sp origin) := by
  refine f.trans b ?_
  rintro x n ⟨l,d,t,y,k,q,ld,tr,kp,v,ca,heap,rest⟩
  have below : x+n≤sp-808 ∨ sp≤x := rest.1
  have heap0 : x+n≤Arena.base+origin ∨ cursor+8≤x := heap
  exact ⟨⟨by omega,l,d,heap,trivial⟩,t,y,k,q,ld,tr,kp,v,ca,by omega,rest⟩

def signature (z : Args) (p : Spec.Params) (msg sk pk : Bytes) :=
  Spec.wotsSign p msg sk pk z.forW.addr

theorem signatureSize (pr : Params r p) :
    (signature z p md sk pk).length=r.wlen*r.n := by
  rw [signature,← sigEq (z:=z) (ds:=Spec.wotsDigits p md) rfl pr.size,sigSize pr.fam,pr.width]

/-- Algorithm 7 over the linked signer's inline code. Both zero digits and all
nonzero chain lengths use the digits computed from this message. The buffer
is kept live because its capacity is reused for the XMSS authentication path. -/
theorem Signer.correct (c : Signer r) (pr : Params r p)
    (e : SignF.Space r.v z.sp s.mem) (pool : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 r.beginLayer) (inp : In r z s len) (hi : len<2^47)
    (msg : outBytes s.mem (z.sp+r.msg) r.n=md) (tre : z.tree<2^64)
    (lay : z.layer<2^32) (leaf : z.kp<2^32)
    (seed : outBytes s.mem (z.sp+r.v.pk) r.n=pk) (sk0 : outBytes s.mem (z.sp+r.v.sk) r.n=sk)
    (budget : origin+3072+4*(r.wlen*r.n) ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 r.outer) s fun t =>
      kept s t ∧ MemFrame s.mem t.mem (changes r z.sp origin) ∧
      (r.n=32 → t.mem.readLE (z.sp+r.amount) 8=len) ∧
      t.mem.readLE (z.sp+r.layer) 8=z.layer ∧ t.mem.readLE (z.sp+r.leaf) 8=z.kp ∧
      ∃ first, origin ≤ first ∧ first ≤ origin+3072 ∧ At r z t first r.wlen (signature z p md sk pk) := by
  have l := c.body.layout
  have lo := e.lo
  have := Append.consts
  have bt : 0x200000+0x27db0≤Arena.base := by decide
  refine bind (c.digits.make l c.amount pr e pool pc inp hi msg (by omega)) ?_
  rintro t tp rt ⟨kt,ft,dp,cap,o,w⟩
  have et := e.pass ft rt (by simp [beginAreas];omega)
  obtain ⟨pk0,sk1,_⟩ := c.digits.core z.sp
  simp at pk0 sk1
  have := w.high
  refine (c.body.finishRows c.start pr tp et w (by rw [← msg,out_len]) tre lay leaf
    ((bytes_frame ft _ _ (by simp [beginAreas];omega)).trans seed)
    ((bytes_frame ft _ _ (by simp [beginAreas];omega)).trans sk0) (by omega)).mono ?_
  rintro u ⟨ku,fu,h,a⟩
  exact ⟨kt.trans ku,joinFrames ft fu w.past,
    fun eq => (fu.readLE _ _ (c.preserve _ _ lo eq)).trans (w.stored eq),h.address,h.leaf,
    o,w.past,w.high,a⟩

end SignChain
end HarnessX86.Process
