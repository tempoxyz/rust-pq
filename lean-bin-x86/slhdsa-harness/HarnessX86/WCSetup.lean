import HarnessX86.WCInit
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

open Part

/-- Only the active frame, newly allocated bytes and the cursor are mutable. -/
def work (sp off next : Nat) :=
  [(sp-120,sp+88),(Arena.base+off,Arena.base+next),(cursor,cursor+8)]

structure Setup (s t : State) (sp pm cp n off : Nat) : Prop where
  stack : t.regs 4 = BitVec.ofNat 64 sp
  dst : t.regs 3 = s.regs 7
  ctxLen : t.regs 12 = BitVec.ofNat 64 n
  msgLen : t.regs 14 = s.regs 2
  ptr : t.regs 13 = BitVec.ofNat 64 (Arena.base+off)
  cap : t.regs 15 = 8
  ctx : t.mem.readLE (sp+24) 8 = cp
  msg : t.mem.readLE (sp+32) 8 = pm
  area : Area t.mem sp (off+8)
  vec : Vec t.mem sp (Arena.base+off) 8 (off+8) (preBytes n)
  saved : slots s t.mem (sp+40) savedList
  frame : MemFrame s.mem t.mem (work sp off (off+8))

theorem setup (s : State) (sp pm cp n off : Nat) (e : Area s.mem sp off)
    (pc : s.rip = 0x223e60#64) (h4 : s.regs 4 = BitVec.ofNat 64 (sp+88))
    (h6 : s.regs 6 = BitVec.ofNat 64 pm) (h1 : s.regs 1 = BitVec.ofNat 64 cp)
    (h8 : s.regs 8 = BitVec.ofNat 64 n) (hn : n < 256)
    (hi : sp+96 ≤ 2^47) (hm : pm < 2^47) (hc : cp < 2^47)
    (hw : s.mem.accessible (sp-8) 96 true) (budget : off+8 ≤ limit) :
    ReachesRet image 0x223ecd s fun t => Setup s t sp pm cp n off := by
  have lo := e.lo
  have bot : cursor+8 ≤ bssEnd := by decide
  have eq : Arena.base+limit = cursor := rfl
  refine chain (start s sp pm cp pc h4 h6 h1 (by omega) hi hm hc hw) ?_
  rintro t tp ⟨t4,t7,t3,t12,t14,mt⟩
  obtain ⟨ft,st,et,rt,ct,pt,vt⟩ := startFacts s sp pm cp off e hm hc mt
  refine chain (grow t .one8 sp sp 1 0 0 0 off 0x223ea3 [] (.inl rfl) tp t4 t7
    ⟨rfl,rfl⟩ et.pool vt lo (Nat.le_refl _) (by omega) (et.wr (by omega) (by omega))
    (et.wr (by omega) (by omega)) (by decide) rt budget) ?_
  rintro u up ⟨u4,su,pu,fu,vu⟩
  change Pool u.mem (off+8) at pu
  change Vec u.mem sp (Arena.base+off) 8 (off+8) [] at vu
  have eu := et.pass fu pu
  have u12 := su.r12.trans (t12.trans h8)
  refine (first u sp (Arena.base+off) n up u4 u12 vu.head vu.pointer (by omega) (by omega)
    hn (eu.wr (by omega) (by omega)) (pu.wr (by omega) (by omega))).mono ?_
  rintro w ⟨w4,w3,w12,w14,w13,w15,mw⟩
  obtain ⟨fw,ew,vw⟩ := leadFacts (n:=n) eu vu mw
  have f := fu.trans fw (rs'' := region sp (Arena.base+off) (off+8))
    (by simp [updated,region];intros;omega)
  refine ⟨w4.trans u4,w3.trans (su.r3.trans t3),w12.trans u12,w14.trans (su.r14.trans t14),
    w13,w15,(f.readLE _ _ (by simp [region];omega)).trans ct,
    (f.readLE _ _ (by simp [region];omega)).trans pt,ew,vw,
    st.frame f (by simp [region,savedList];omega),ft.trans f (by simp [region,work];intros;omega)⟩

end Context
end HarnessX86.Process
