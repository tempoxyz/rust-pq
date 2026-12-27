import HarnessX86.ZInstall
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

def signature (v : Z) (p : Spec.Params) (m : Memory) (a len : Nat) :=
  Spec.slhSignInternal p (outBytes m a len) (outBytes m Verify.seed (4*v.n)) (outBytes m v.nonce v.n)

theorem blockOf (m : Memory) (n : Nat) (hw : p.n=n) (i : Nat) (b : i≤3) :
    Spec.block p (outBytes m Verify.seed (4*n)) i=outBytes m (Verify.seed+i*n) n := by
  have := Nat.mul_le_mul_right n b
  rw [Spec.block,hw,← out_drop _ _ _ _ (by omega),← out_take _ _ _ _ (by omega)]

theorem isInternal (hw : p.n=v.n) (m : Memory) (sp par out ptr a len : Nat) :
    SignHT.assembled (SignHT.payload sp par out ptr p (fullDigest v p m a len)
      (outBytes m Verify.seed v.n) (outBytes m v.pub v.n)) p (random v p m a len)=signature v p m a len := by
  rw [signature,← SignHT.internal sp par out ptr,blockOf m v.n hw 1 (by decide),
    blockOf m v.n hw 0 (by decide),blockOf m v.n hw 2 (by decide),blockOf m v.n hw 3 (by decide)]
  simp only [Nat.zero_mul,Nat.add_zero,Nat.one_mul]
  rfl

structure Signer (v : Z) (p : Spec.Params) : Prop where
  entry : Engine v
  parser : Parser v p
  setup : Execute v
  body : SignHT.Body v.h

def returned (v : Z) (sp out off : Nat) := (out,out+24)::touched v sp off

/-- Algorithm 19, from the linked signer entry through RET, for arbitrary
secret key bytes, additional randomness and encoded messages. -/
theorem Signer.correct (c : Signer v p)
    (e : Room v sp out ra s.mem) (g : Shared s.mem off) (q : Verify.Params s.mem par p)
    (pc : s.rip=BitVec.ofNat 64 v.s.entry) (h : Entry v s sp par out a len)
    (bot : Arena.base≤a) (top : a+len≤Arena.base+off) (pos : 0<len) (bg : off+971000≤limit) :
    ReachesRet image (BitVec.ofNat 64 ra) s fun t =>
      t.regs 4=BitVec.ofNat 64 (sp+v.s.frame) ∧ saved s t ∧
      MemFrame s.mem t.mem (returned v sp out off) ∧ SignHT.Output t.mem out (signature v p s.mem a len) := by
  have pr := c.parser.profile
  have l := c.entry.front.layout
  have := pr.digest
  refine chain (c.entry.run pr e g q pc h bot top pos (by omega)) ?_
  rintro t tp ⟨ready,pool,ft⟩
  refine chain (install l c.parser c.setup ready tp (by omega) (by omega) pool) ?_
  rintro u up ⟨fu,tr,pu,⟨env,par,dg,data,spill,start,legal,r⟩⟩
  refine (c.body.correct pr tr env par dg data pu (by omega) spill start legal r).mono ?_
  rintro w ⟨w4,sv,fw,result⟩
  rw [isInternal (pr.width.trans c.entry.equal)] at result
  have f := ft.trans fu (rs'':=touched v sp off) (by simp [touched,SignHT.used,Z.s];intros;omega)
  exact ⟨w4,sv,f.trans fw (by
    simp [returned,touched,SignHT.writesTo,SignHT.used,SignHT.payload,Z.s];intros;omega),result⟩

end PrfMsg
end HarnessX86.Process
