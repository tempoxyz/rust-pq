import HarnessX86.MGLast
import HarnessX86.MGLoop
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Mgf
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (sha width)
variable {wide : Bool} {i0 idx out seed pos want dest h baseOff left budget : Nat}

theorem truncate (wide : Bool) (xs : Bytes) (wi : 8≤want) (hw : want≤64) :
    let bytes := chunks wide xs (rounds wide want)
    (Spec.mgf1 (sha wide) (width wide) xs want).length=want ∧
      bytes.take want=Spec.mgf1 (sha wide) (width wide) xs want := by
  intro bytes
  have le : want≤bytes.length := by unfold bytes;rw [chunkLen];exact (roundsSize wide wi hw).2
  change (bytes.take want).length=want ∧ _
  exact ⟨by rw [List.length_take,Nat.min_eq_left le],rfl⟩

theorem storeVec (e : Scratch.Space sp (top wide) m) (p : Pool m (off+want))
    (lb : sp+top wide≤d) (wi : 8≤want) (hw : want≤64)
    (x : outBytes m (Arena.base+off) want=ys) (sz : ys.length=want) :
    let u := commit wide m sp d (Arena.base+off) want
    MemFrame m u [(sp+digest wide,sp+top wide),(d,d+24)] ∧ Pool u (off+want) ∧
    Vec u d (Arena.base+off) want (off+want) ys := by
  intro u
  have lo := e.low
  have d0 := dim wide
  have ww := width_ok wide
  have c := p.free
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  have f : MemFrame m u [(sp+digest wide,sp+top wide),(d,d+24)] := by
    unfold u commit
    iterate 4 apply memFrame_write_in _ _ _ _ (by simp <;> intros <;> omega)
    exact MemFrame.refl _ _
  refine ⟨f,p.pass f (by simp;omega) (by simp;omega),?_,?_,?_,?_,by omega,by omega,by intros;omega⟩
  · rw [show u=commit wide m sp d (Arena.base+off) want by rfl,commit,
      readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [show u=commit wide m sp d (Arena.base+off) want by rfl,commit,readLE_writeLE_self,
      Nat.mod_eq_of_lt (by omega)]
  · unfold u commit
    simp (disch:=omega) only [readLE_writeLE_disjoint,readLE_writeLE_self,sz,Nat.mod_eq_of_lt (show want<256^8 by omega)]
  · rw [sz,bytes_frame f _ _ (by simp;omega),x]

theorem generate (e : Inputs wide sp seed len origin s.mem xs) (p : Pool s.mem origin)
    (pc : s.rip=BitVec.ofNat 64 (header wide)) (h4 : s.regs 4=BitVec.ofNat 64 sp)
    (g : track wide s len 0) (v : Vec s.mem (sp+acc wide) 1 0 origin [])
    (l : s.mem.readLE (sp+24) 8=want) (wi : 8≤want) (hw : want≤64)
    (dd : s.mem.readLE (sp+destSlot wide) 8=d) (lb : sp+top wide≤d)
    (hd : d+24≤2^47) (wd : s.mem.accessible d 24 true) :
    ReachesRet image (BitVec.ofNat 64 (restore wide)) s fun u =>
      u.regs 4=BitVec.ofNat 64 sp ∧ result wide sp d origin want xs s.mem u.mem := by
  have hi := e.space.high
  have lo := e.space.low
  have room := e.facts.budget
  have dim0 := dim wide
  have ww := width_ok wide
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (run e p pc h4 g v l wi hw) ?_
  rintro t tp ⟨t4,f,c,⟨a,k,kl,ku,ta,pt,vt⟩⟩
  have et := e.pass f
  have hlen := (fixedLen e f).1.trans l
  have full := (roundsSize wide wi hw).2
  obtain ⟨l0,u0,_⟩ := vt.right pt (by omega)
  obtain ⟨sz,first⟩ := truncate wide xs wi hw
  have src : outBytes t.mem a want=Spec.mgf1 (sha wide) (width wide) xs want := by
    have vh := vt.value
    rw [chunkLen] at vh
    rw [out_take _ _ _ _ full,vh,first]
  refine chain (takeRequest wide t sp a want tp t4 ta c hlen (by omega) hi (et.space.wr (by omega) (by omega))) ?_
  rintro u up ⟨u15,ua,ug,mu⟩
  refine chain (Scratch.fresh et.space pt ug up mu (by cases wide <;> decide) (by omega)
    (by omega) wi (by omega)) ?_
  rintro w wp ⟨w4,gw,fw,pw,vw⟩
  have ew := et.space.pass fw (by simp [Scratch.freshArea];omega)
  have sw : outBytes w.mem a want=Spec.mgf1 (sha wide) (width wide) xs want :=
    (bytes_frame fw _ _ (by simp [Scratch.freshArea];omega)).trans src
  refine chain (takeCall wide w sp a want _ wp w4 ((outPass gw wide).trans ua) (gw.r15.trans u15)
    (by omega) hi (ew.wr (by omega) (by omega)) pw.got vw.pointer vw.len) ?_
  rintro y yp ⟨y15,yz,yg,my⟩
  refine chain (Scratch.copyToHeap ew pw yg yp my (by cases wide <;> decide)
    (by omega) (by omega) (by omega) (by omega) (pw.rd (by omega) (by omega))) ?_
  rintro z zp ⟨z4,gz,fz,pz,xz⟩
  have ex := ew.pass fz (by simp;omega)
  have kf := fw.trans fz (rs'':=bodyArea wide sp origin)
    (by simp [Scratch.freshArea,bodyArea,partialArea];intros;omega)
  have all := f.trans kf (rs'':=bodyArea wide sp origin) (fun _ _ o => ⟨o,o⟩)
  refine (finish wide z sp _ _ d zp z4 ((emptPass gz wide).trans yz) (gz.r15.trans y15)
    ((fixedLen e all).1.trans l) ((fixedLen e all).2.trans dd)
    ((fz.readLE _ _ (by simp;omega)).trans vw.head)
    ((fz.readLE _ _ (by simp;omega)).trans vw.pointer) lb
    (ex.wr (by omega) (by omega)) hw hd ((all.accessible _ _ _).trans wd)).mono ?_
  rintro u' ⟨u4,mu'⟩
  obtain ⟨fu,pu,vu⟩ := storeVec ex pz lb wi hw (xz.trans sw) sz
  rw [mu']
  exact ⟨u4,all.trans fu (by simp [bodyArea,partialArea,outcome];intros;omega),k,kl,by omega,pu,vu⟩


end Sha.Mgf
end HarnessX86.Process
