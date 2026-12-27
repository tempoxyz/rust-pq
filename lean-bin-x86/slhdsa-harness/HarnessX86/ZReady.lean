import HarnessX86.ZInvoke
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace PrfMsg
open Arena
variable {v : Z} {s t u : State} {m m1 m2 : Memory}
  {sp i j pos k x y off origin ptr cap d ret len a par out ra : Nat}
  {p : Spec.Params} {xs ys md sk pk dg msg rand : Bytes} {rs : List (Nat × Nat)}

variable {caller : State}
def touched (v : Z) (sp off : Nat) :=
  [(sp-4096,sp+v.s.save+48),(Arena.base+off,cursor+8)]

structure Ready (v : Z) (p : Spec.Params) (caller t : State) (sp par out ra ptr : Nat)
    (r dg sk pk : Bytes) : Prop where
  stack : t.regs 4=BitVec.ofNat 64 (sp-16)
  reg : t.regs 12=BitVec.ofNat 64 par
  params : t.mem.readLE (sp+v.s.par) 8=par
  dst : Destination v sp out t
  nonce : outBytes t.mem (sp+v.s.r) v.n=r
  secret : outBytes t.mem (sp+v.s.sk) v.n=sk
  publicSeed : outBytes t.mem v.pub v.n=pk
  space : SignF.Space v.s sp t.mem
  trailer : SignHT.Trailer v.h sp out ra caller t.mem
  input : t.mem.accessible inputBase inputSize false
  record : Verify.Params t.mem par p
  head : t.mem.readLE (sp+v.s.ho+8) 8=ptr
  size : t.mem.readLE (sp+v.s.ho+16) 8=p.m
  data : outBytes t.mem ptr p.m=dg

theorem Engine.run (c : Engine v) (pr : Verify.Profile v.s.v p)
    (e : Room v sp out ra s.mem) (g : Shared s.mem off) (q : Verify.Params s.mem par p)
    (pc : s.rip=BitVec.ofNat 64 v.s.entry) (h : Entry v s sp par out a len)
    (bot : Arena.base≤a) (top : a+len≤Arena.base+off) (pos : 0<len) (bg : off+p.m≤limit) :
    ReachesRet image (BitVec.ofNat 64 v.hm) s fun t =>
      Ready v p s t sp par out ra (Arena.base+off) (random v p s.mem a len) (fullDigest v p s.mem a len)
        (outBytes s.mem Verify.seed v.n) (outBytes s.mem v.pub v.n) ∧
      Pool t.mem (off+p.m) ∧ MemFrame s.mem t.mem (touched v sp off) := by
  have l := c.front.layout
  have lo := e.space.lo
  have := q.top
  have := Append.consts
  have := l.stack
  have := g.pool.free
  have := l.input
  have := c.protectedData
  have aa : 0x200000+0x27db0≤Arena.base ∧ cursor+8=inputBase := by decide
  have pb : inputBase≤v.pub ∧ v.pub+v.n≤bssEnd := by unfold Z.pub;unfold Verify.seed at *;omega
  have nr := pr.width.trans c.equal
  refine bind (c.toCode.correct pr.family nr e (by omega) pc h pos (by omega)
    (g.pool.rd bot (by omega))) ?_
  rintro t tp rt ht
  have ft := ht.frame
  have et := e.space.pass ft rt (by simp [openArea];omega)
  have qt := q.frame ft (by simp [openArea];omega)
  have gt := g.pass ft rt (by simp [openArea];omega) (by simp [openArea];omega)
  refine bind (c.request pr et gt (by rw [ft.accessible];exact e.input) qt tp ht bot top pos bg) ?_
  rintro u up ru ⟨u4,u5,u12,fu,pool,vec⟩
  have f := ft.trans fu (rs'':=touched v sp off) (by simp [touched,openArea,invoked];intros;omega)
  have val := vec.value
  have size := vec.len
  have sz : (fullDigest v p s.mem a len).length=p.m := by
    simp only [fullDigest,Spec.Hmsg,pr.family,Spec.shake256_length]
  rw [sz] at val size
  refine ReachesRet.done up ⟨⟨u4,u12,(fu.readLE _ _ (by simp [invoked];omega)).trans ht.parameters,
    ⟨fun n => u5.trans (ht.dst.1 n),fun n => (fu.readLE _ _ (by simp [invoked];omega)).trans (ht.dst.2 n)⟩,
    (bytes_frame fu _ _ (by simp [invoked];omega)).trans ht.rand,
    (bytes_frame fu _ _ (by simp [invoked];omega)).trans ht.key,
    bytes_frame f _ _ (by simp [touched];omega),e.space.pass f (ru.trans rt) (by simp [touched];omega),
    ht.trailer.pass (callZone l fu),(f.accessible _ _ _).trans e.input,q.frame f (by simp [touched];omega),
    vec.pointer,size,val⟩,pool,f⟩

end PrfMsg
end HarnessX86.Process
