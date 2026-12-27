import HarnessX86.VConstants
import HarnessX86.VParsed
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

theorem Profile.stride (pr : Profile v p) : Verify.stride v.n p.hp = p.xmssSigBytes := by
  rw [Spec.Params.xmssSigBytes,Spec.Params.len,pr.lg.1,pr.lg.2,pr.width];rfl

theorem Profile.fors (pr : Profile v p) : cells p.a p.k*v.n = p.forsSigBytes := by
  rw [Spec.Params.forsSigBytes,pr.width];rfl

theorem Profile.size (pr : Profile v p) : payload v.n p.a p.k p.hp p.d = p.sigBytes := by
  rw [payload,pr.fors,pr.stride,pr.form]

def during (v : V) (sp : Nat) := [(sp-2048,sp+v.frame-8),(Arena.base,cursor+8)]

theorem Area.during (e : Area v sp m) (f : MemFrame m m1 (Verify.during v sp)) (r : m1.regions=m.regions) :
    Area v sp m1 := by
  obtain ⟨a,b,c,d,_⟩ := bot
  have := e.lo
  exact e.pass f r (by simp [Verify.during];omega)

theorem toDuring (f : MemFrame m m1 (internal v sp)) :
    MemFrame m m1 (during v sp) :=
  f.mono (by simp [internal,during,V.frame];intros;omega)

theorem Params.during (e : Params m par p) (f : MemFrame m m1 (Verify.during v sp))
    (lo : bssEnd+2048 ≤ sp) : Params m1 par p := by
  have := e.top
  have : 0x2034ec ≤ Arena.base ∧ 0x2034ec ≤ bssEnd := by decide
  exact e.frame f (by simp [Verify.during];omega)

theorem untouched (lo : bssEnd+2048 ≤ sp) (b : inputBase ≤ a) (h : a+n ≤ bssEnd)
    (f : MemFrame m m1 (during v sp)) : outBytes m1 a n = outBytes m a n :=
  bytes_frame f _ _ (by have := bot.2.2.1;simp [during];omega)

def privateUse (v : V) (sp : Nat) : List (Nat × Nat) :=
  [(sp-2048,sp),(sp+v.root,sp+v.root+v.n),(sp+v.co,sp+v.ho+24),(Arena.base,cursor+8)]

def paramsSafe (v : V) := ∀ sp, bssEnd+2048 ≤ sp →
  Outside (sp+v.hp) 8 (privateUse v sp) ∧ Outside (sp+v.ka) 8 (privateUse v sp) ∧
  Outside (sp+v.dl) 8 (privateUse v sp) ∧ Outside (sp+v.sl) 8 (privateUse v sp)

def below (v : V) (sp : Nat) := [(sp-8,sp),(sp+v.hp,sp+v.dl+8)]

structure FrontShape (v : V) : Prop where
  p : paramsSafe v
  order : v.hp+8 ≤ v.ka ∧ v.ka+8 ≤ v.sl ∧ v.sl+8 ≤ v.dl ∧ v.dl+8 ≤ v.save
  bounds : v.root+v.n ≤ v.co ∧ v.co+24 ≤ v.ho ∧ v.ho+24 ≤ v.save

theorem frontShape16 : FrontShape v16 := by
  refine ⟨?_,by decide,by decide⟩
  intro sp lo
  have : cursor+8 ≤ bssEnd := by decide
  simp [privateUse] <;> omega
theorem frontShape24 : FrontShape v24 := by
  refine ⟨?_,by decide,by decide⟩
  intro sp lo
  have : cursor+8 ≤ bssEnd := by decide
  simp [privateUse] <;> omega
theorem frontShape32 : FrontShape v32 := by
  refine ⟨?_,by decide,by decide⟩
  intro sp lo
  have : cursor+8 ≤ bssEnd := by decide
  simp [privateUse] <;> omega

theorem FrontShape.subset (b : FrontShape v) (f : MemFrame m m1 (privateUse v sp)) :
    MemFrame m m1 (internal v sp) := by
  have := b.bounds
  exact f.mono (by simp [privateUse,internal];intros;omega)

theorem ParamsOnStack.pass {hp k d len : Nat} (b : ParamsOnStack v s sp hp k d len)
    (l : FrontShape v) (lo : bssEnd+2048 ≤ sp) (f : MemFrame s.mem t.mem (privateUse v sp)) :
    ParamsOnStack v t sp hp k d len := by
  obtain ⟨ah,ak,ad,al⟩ := l.p sp lo
  exact ⟨(f.readLE _ _ ah).trans b.height,(f.readLE _ _ ak).trans b.trees,
    (f.readLE _ _ ad).trans b.levels,(f.readLE _ _ al).trans b.len⟩

end Verify
end HarnessX86.Process
