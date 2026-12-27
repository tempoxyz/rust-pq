import HarnessX86.SRows
import HarnessX86.SInit
import HarnessX86.BaseB
import HarnessX86.SCall
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace SignF
open Arena
variable {v : S} {z : Args} {s t u : State} {m m1 m2 : Memory}
  {sp i j d a k off origin ptr cap T L dp x y len : Nat}
  {p : Spec.Params} {xs ys md sk pk dg : Bytes} {rs : List (Nat × Nat)}

/-- Inputs surviving from the digest parse through the last tree. -/
structure Input where
  sp : Nat
  tree : Nat
  kp : Nat
  md : Nat
  sk : Bytes
  pk : Bytes
  msg : Bytes
  par : Nat
  out : Nat

def Input.args (q : Input) (p : Spec.Params) (ptr origin : Nat) : Args :=
  ⟨q.sp,q.tree,q.kp,p.a,p.k,q.md,ptr,origin,Spec.base2b q.msg p.a p.k,q.sk,q.pk⟩
def Input.bits (q : Input) (p : Spec.Params) : BaseB.Args :=
  ⟨q.sp,p.a,p.k,q.md,p.mdBytes,BitVec.ofNat 64 q.tree⟩
def Input.address (q : Input) : Spec.Adrs := ⟨0,q.tree,Spec.FORS_TREE,q.kp,0,0⟩
def Input.fors (q : Input) (p : Spec.Params) := Spec.forsSign p q.msg q.sk q.pk q.address
def Input.root (q : Input) (p : Spec.Params) :=
  Spec.forsPkFromSig p (q.fors p) q.msg q.pk q.address

variable {q : Input}

structure Program (v : S) : Prop where
  parse : BaseB.Code v.b
  start : Start v
  safe : Safe v
  fresh : Fresh v
  sign : Engine v
  call : ToRoot v
  trees : Forest.Code v.v.f
  dims : Verify.Layout v.v
  len : v.b.extent ≤ v.save
  regs : v.b.spare = 15 ∧ (v.n≠16 → v.b.hasWidth=true ∧ v.b.width=13)
  above : v.ad+20 ≤ v.save ∧ v.fptr+8 ≤ v.save ∧ v.ht<2^47

theorem program16 : Program s16 :=
  ⟨BaseB.codeSign16,start16,safe16,fresh16,engine16,root16,Forest.code16,Verify.layout16,
   by decide,by decide,by decide⟩
theorem program24 : Program s24 :=
  ⟨BaseB.codeSign24,start24,safe24,fresh24,engine24,root24,Forest.code24,Verify.layout24,
   by decide,by decide,by decide⟩
theorem program32 : Program s32 :=
  ⟨BaseB.codeSign32,start32,safe32,fresh32,engine32,root32,Forest.code32,Verify.layout32,
   by decide,by decide,by decide⟩

theorem Program.width (c : Program v) (pr : Verify.Profile v.v p) : p.n=v.n :=
  pr.width.trans c.sign.layout.width.1

theorem Input.size (v : S) (pr : Verify.Profile v.v p) :
    (q.fors p).length=p.forsSigBytes := by
  have h := @forestSize (q.args p 0 0) p.k p pr.family
  rw [← Nat.mul_assoc] at h
  exact (congrArg List.length (forest_eq (z:=q.args p 0 0) (md:=q.msg) (p:=p) rfl rfl rfl)).symm.trans h

theorem Program.forest (c : Program v) (pr : Verify.Profile v.v p) (e : Ready v (q.args p dp origin) s.mem)
    (pc : s.rip = BitVec.ofNat 64 v.b.done) (h4 : s.regs 4 = BitVec.ofNat 64 q.sp)
    (h15 : s.regs 15 = BitVec.ofNat 64 q.tree) (hw : v.n≠16 → s.regs 13 = BitVec.ofNat 64 p.a)
    (rd : s.mem.readLE (q.sp+v.tmp+8) 8 = dp) (pool : Pool s.mem origin)
    (budget : origin+4*p.forsSigBytes ≤ limit) :
    ReachesRet image (BitVec.ofNat 64 v.stop) s fun t =>
      MemFrame s.mem t.mem (full v q.sp origin) ∧ reload v (q.args p dp origin) t ∧
      AtRow v (q.args p dp origin) t p.k (q.fors p) := by
  let z := q.args p dp origin
  refine bind (init c.start c.safe c.fresh e pc h4 h15 hw rd pool) ?_
  rintro t tp _ ⟨ft,et,bv,r⟩
  have bound : z.origin+4*(z.k*((1+z.a)*v.n)) ≤ limit := by
    rw [← c.width pr,← Nat.mul_assoc z.k];exact budget
  have form : SignF.forest z p z.k = q.fors p :=
    forest_eq (z:=z) (md:=q.msg) (p:=p) rfl rfl rfl
  have := e.k.1
  refine (c.sign.rows (i:=0) pr.family (c.width pr) bound (z.k-1) et tp
    ⟨1,0,origin,bv,r⟩ (by dsimp only [z];omega)).mono ?_
  rintro u ⟨fu,rl,ar⟩
  rw [form] at ar
  exact ⟨ft.trans fu (by simp [full,area,localArea,z,Input.args];intros;omega),rl,ar⟩

end SignF
end HarnessX86.Process
