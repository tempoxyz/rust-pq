import HarnessX86.MPath
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignTree
open Arena
open SignChain (Args)
variable {w : M} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len hp : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

def changes (w : M) (sp origin : Nat) :=
  (sp-4096,sp) :: (sp+w.q.src,sp+w.q.src+w.n) :: (sp+w.q.d,sp+w.q.d+24) ::
    (Arena.base+origin,cursor+8) :: SignChain.changes w.c sp origin

def Only (w : M) : Prop :=
  ∀ sp origin, bssEnd+4096≤sp →
    Outside (sp+w.v.hp) 8 (SignChain.changes w.c sp origin) ∧
    Outside (sp+w.v.pk) w.n (SignChain.changes w.c sp origin) ∧
    Outside (sp+w.v.sk) w.n (SignChain.changes w.c sp origin) ∧
    (w.n=32 → Outside (sp+w.c.amount) 8 (area w sp origin))

macro "st_only" : tactic => `(tactic| (
  have := Append.consts.2.2.1
  intro sp origin lo
  simp [M.v,M.n,M.q,SignChain.changes,SignChain.allRows,SignChain.area,SignChain.one,
    SignChain.work,SignChain.scratch,SignChain.ab,area,childArea,SignChain.C.amount] <;> omega))

theorem only16 : Only m16 := by st_only
theorem only24 : Only m24 := by st_only
theorem only32 : Only m32 := by st_only

theorem afterWots (e : SignF.Space w.v z.sp m) (l : Only w)
    (f : MemFrame m m1 (SignChain.changes w.c z.sp origin)) (rt : m1.regions=m.regions)
    (tre : z.tree<2^64) (lay : z.layer<2^32) (leaf : z.kp<2^hp)
    (seed : outBytes m (z.sp+w.v.pk) w.n=pk) (sk0 : outBytes m (z.sp+w.v.sk) w.n=sk)
    (bits : 0<hp ∧ hp≤9) (height : m.readLE (z.sp+w.v.hp) 8=hp)
    (addr : m1.readLE (z.sp+w.c.layer) 8=z.layer) (kp : m1.readLE (z.sp+w.c.leaf) 8=z.kp) :
    Env w z m1 hp pk sk := by
  have lo := e.lo
  have : 0x200000+0x27db0 ≤ Arena.base := by decide
  have := Append.consts
  obtain ⟨hp0,pk0,sk1,_⟩ := l z.sp origin lo
  exact ⟨e.pass f rt (by simp [SignChain.changes,SignChain.allRows,SignChain.area,SignChain.one,
    SignChain.work,SignChain.scratch,SignChain.ab];omega),
    ⟨(bytes_frame f _ _ pk0).trans seed,(bytes_frame f _ _ sk1).trans sk0,addr,kp,
    (f.readLE _ _ hp0).trans height⟩,tre,lay,leaf,bits⟩

theorem combine (f : MemFrame m m1 (SignChain.changes w.c sp origin))
    (a : MemFrame m1 m2 (area w sp off)) (h : origin≤off) : MemFrame m m2 (changes w sp origin) := by
  refine f.trans a ?_
  rintro x n ⟨below,dst,d,heap,rest⟩
  have heap0 : x+n≤Arena.base+origin ∨ cursor+8≤x := heap
  exact ⟨rest,d,by omega,below,dst,trivial⟩

def sig (z : Args) (p : Spec.Params) (msg sk pk : Bytes) := Spec.xmssSign p msg sk z.kp pk (ad z)
theorem lengthSig (pr : SignChain.Params w.c p) : (sig z p md sk pk).length=p.xmssSigBytes := by
  rw [sig,← blockEq,blockSize pr,pr.size,Spec.Params.xmssSigBytes,pr.width]

theorem size (c : Code w) (pr : SignChain.Params w.c p) (b : p.hp≤9) :
    0<p.xmssSigBytes ∧ p.xmssSigBytes≤2432 := by
  have := c.wots.body.chain.layout.width
  rw [Spec.Params.xmssSigBytes,← pr.size,pr.width]
  have n : w.c.n≤32 := by omega
  have h : w.c.wlen+p.hp ≤ 76 := by unfold SignChain.C.wlen;omega
  exact ⟨Nat.mul_pos (by unfold SignChain.C.wlen;omega) (by omega),Nat.mul_le_mul h n⟩

structure Result (w : M) (z : Args) (s : State) (origin len hp : Nat) (xs : Bytes) : Prop where
  regs : Regs w z s hp xs.length
  layer : s.mem.readLE (z.sp+w.c.layer) 8=z.layer
  leaf : s.mem.readLE (z.sp+w.c.leaf) 8=z.kp
  cached : w.n=32 → s.mem.readLE (z.sp+w.c.amount) 8=len
  vector : ∃ ptr off, Pool s.mem off ∧ origin≤off ∧ off≤origin+12800 ∧
    Arena.base+origin ≤ ptr ∧ ptr+xs.length≤Arena.base+off ∧
    s.regs w.q.pr=BitVec.ofNat 64 ptr ∧ outBytes s.mem ptr xs.length=xs

end SignTree
end HarnessX86.Process
