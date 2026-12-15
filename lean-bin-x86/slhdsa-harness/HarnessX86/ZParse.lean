import HarnessX86.ZPlan
import HarnessX86.ZMask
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

open Verify (field fieldLt raw_tree raw_leaf)
variable {caller : State} {r : Bytes}

structure Parser (v : Z) (p : Spec.Params) : Prop where
  profile : Verify.Profile v.s.v p
  cut : Cut v
  gap : Reserved v
  mask : Mask v
  tree : TreeField v p.a p.k p.h p.hp p.m p.mdBytes p.treeBytes
  leaf : LeafField v p.a p.k p.h p.hp p.m p.mdBytes p.treeBytes p.leafBytes
  sizes : p.treeBytes≤8 ∧ p.leafBytes≤8

structure Parsed (v : Z) (p : Spec.Params) (s : State) (sp out ptr T L : Nat) : Prop where
  plan : Plan v s.mem sp ptr p.a p.k p.hp p.mdBytes
  reg : postMask v s sp out p.a ptr T L
  shift : s.mem.readLE (sp+v.s.shift) 8=p.hp
  mask : s.mem.readLE (sp+v.h.mask) 8=2^p.hp-1

theorem Parser.read (d : Parser v p) (e : Ready v p caller s sp par out ra ptr r dg sk pk)
    (pc : s.rip=BitVec.ofNat 64 v.hm) (up : ptr+p.m≤sp-16) (rd : s.mem.accessible ptr p.m false) :
    ReachesRet image (BitVec.ofNat 64 v.formPC) s fun t =>
      MemFrame s.mem t.mem (parseA v sp) ∧ Parsed v p t sp out ptr (Spec.digestTree p dg) (Spec.digestLeaf p dg) := by
  have pr := d.profile
  have lo := e.space.lo
  have hi := e.space.hi
  have wr := e.space.wr (x:=sp) (y:=v.s.save) (by omega) (by omega)
  have := e.record.top
  have : 0x2034ec≤bssEnd := by decide
  have := pr.valid.m_eq
  have := pr.digest
  have := pr.valid.hp_le
  refine chain (d.tree s sp ptr par out pc e.stack e.reg e.dst.1 (by omega) hi wr (by omega) e.record.read
    e.record.high e.record.fixed.height e.record.fixed.level e.record.fixed.trees e.head e.size up rd) ?_
  rintro t tp ⟨reg,mt⟩
  obtain ⟨ft,g⟩ := d.cut s.mem sp ptr p.a p.k p.hp p.mdBytes (by omega)
    pr.valid.a_le pr.valid.k_le pr.valid.hp_le (by omega)
  rw [← mt] at ft g
  have bt : field s.mem (ptr+p.mdBytes) p.treeBytes < 2^64 :=
    Nat.lt_of_lt_of_le (fieldLt ..) (Nat.pow_le_pow_right (by decide : 0<256) d.sizes.1)
  refine chain (d.leaf t sp ptr out _ tp reg bt hi ((ft.accessible _ _ _).trans wr)
    g.high (Verify.lowWord g.high (by omega)) g.src (by omega) ((ft.accessible _ _ _).trans rd)) ?_
  rintro u upc ⟨regs,mu⟩
  have bl : field t.mem (ptr+(p.mdBytes+p.treeBytes)) p.leafBytes < 2^64 :=
    Nat.lt_of_lt_of_le (fieldLt ..) (Nat.pow_le_pow_right (by decide : 0<256) d.sizes.2)
  refine (d.mask u sp out p.a ptr _ _ p.hp upc regs (by rw [mu];exact g.high) hi
    (by rw [mu,ft.accessible];exact wr) pr.valid.hp_le pr.valid.hp_pos bl).mono ?_
  rintro w ⟨rs,mw⟩
  have root := raw_tree pr s.mem ptr
  have leaf := raw_leaf pr s.mem ptr
  rw [e.data] at root leaf
  have eq : field t.mem (ptr+(p.mdBytes+p.treeBytes)) p.leafBytes=
      field s.mem (ptr+(p.mdBytes+p.treeBytes)) p.leafBytes := by
    unfold field
    rw [bytes_frame ft _ _ (d.gap.stack sp _ _ (by omega)).2]
  rw [eq,← root,← leaf] at rs
  rw [mu] at mw
  have mask : v.h.mask=v.s.shift+8 := rfl
  have fm : MemFrame t.mem w.mem [(sp+v.s.shift,sp+v.s.shift+16)] := by
    rw [mw,maskMem]
    repeat apply memFrame_write_in _ _ _ _ (by simp [mask] <;> intros <;> omega)
    exact MemFrame.refl _ _
  have f : MemFrame s.mem w.mem (parseA v sp) :=
    ft.trans fm (by intro a n h;exact ⟨h.2,h.1,trivial⟩)
  have := d.gap.b
  have := Nat.pow_le_pow_right (by decide : 0<2) pr.valid.hp_le
  refine ⟨f,⟨?_,?_,?_,?_,?_⟩,rs,?_,?_⟩
  · exact (fm.readLE _ _ (by simp;omega)).trans g.high
  · exact (fm.readLE _ _ (by simp;omega)).trans g.src
  · exact (fm.readLE _ _ (by simp;omega)).trans g.treeCount
  · exact (fm.readLE _ _ (by simp;omega)).trans g.len
  · exact fun n => (fm.readLE _ _ (by simp;omega)).trans (g.level n)
  · rw [mw,maskMem,readLE_writeLE_disjoint _ _ (by omega),
      readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [mw,maskMem,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

end PrfMsg
end HarnessX86.Process
