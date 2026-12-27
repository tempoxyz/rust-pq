import HarnessX86.HGet
import HarnessX86.Finalize
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace HMsg
variable {z : H} {s t u : State} {m m1 : Memory} {sp off d r seed root a len n ret : Nat}
open Arena
variable {p : Nat} {bs : Bytes}

def tmp (sp d : Nat) := [(sp-8,sp),(sp+232,sp+440),(d,d+24)]

theorem Back.duplicate (b : Back z) (s : State) (sp d n p : Nat)
    (e : Space s.mem sp) (g : HasCopy s.mem)
    (pc : s.rip = BitVec.ofNat 64 z.afterSet) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r3 : s.regs 3 = BitVec.ofNat 64 n) (r14 : s.regs 14 = BitVec.ofNat 64 p)
    (dw : s.mem.accessible d 24 true) (dst : s.mem.readLE sp 8 = d)
    (away : sp+504 ≤ d) (top : d+24 ≤ 2^47) (hp : p < 2^47) (hn : n < 2^47) :
    ReachesRet image (BitVec.ofNat 64 z.afterCopy) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = BitVec.ofNat 64 n ∧
      u.regs 14 = BitVec.ofNat 64 p ∧ u.regs 15 = BitVec.ofNat 64 (sp+232) ∧
      MemFrame s.mem u.mem (tmp sp d) ∧ Header u.mem d p n ∧
      sponge u.mem (sp+232) = sponge s.mem (sp+16) := by
  have lo := e.lo
  have hi := e.hi
  have ra : z.afterCopy < 2^47 := by have := b.bound;unfold H.afterCopy;omega
  refine chain (b.clone s sp n d p pc r4 r3 r14 lo away top hp hn
    (e.wr (by omega) (by omega)) dw dst g) ?_
  rintro t tp ⟨t4,t7,t6,t2,t3,t14,t15,mt⟩
  let v := {s with mem := header s.mem d p n}
  obtain ⟨fv,hv⟩ := header_ok s.mem d p n hp hn
  have ev := e.pass fv
  refine (copy_call v t sp (sp+232) (sp+16) z.afterCopy tp t4 t7 t6 t2 mt (by omega) (by omega) ra
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (ev.wr (by omega) (by omega)) (accessible_read_of_write _ (ev.wr (by omega) (by omega)))
    (ev.wr (by omega) (by omega))).mono ?_
  rintro u ⟨u4,su,fu,eq⟩
  refine ⟨u4,su.r3.trans (t3.trans r3),su.r14.trans (t14.trans r14),su.r15.trans t15,
    fv.trans fu (by simp [tmp];intros;omega),hv.pass fu (by simp;omega),?_⟩
  exact eq.trans (sponge_frame fv _ (by simp;omega))

def hashWrites (sp p n : Nat) := [(sp-296,sp),(sp+232,sp+432),(p,p+n)]

theorem Back.digest (b : Back z) (s : State) (sp p n : Nat) (e : Space s.mem sp) (g : Tables s.mem)
    (pc : s.rip = BitVec.ofNat 64 z.afterCopy) (r4 : s.regs 4 = BitVec.ofNat 64 sp)
    (r3 : s.regs 3 = BitVec.ofNat 64 n) (r14 : s.regs 14 = BitVec.ofNat 64 p)
    (r15 : s.regs 15 = BitVec.ofNat 64 (sp+232)) (hp : p+n ≤ sp-296)
    (hw : s.mem.accessible p n true) (pos : s.mem.readLE (sp+232+200) 8 < 136) :
    ReachesRet image (BitVec.ofNat 64 z.afterFinish) s fun u =>
      u.regs 4 = BitVec.ofNat 64 sp ∧ MemFrame s.mem u.mem (hashWrites sp p n) ∧
      outBytes u.mem p n = Spec.Keccak.squeeze (Spec.Keccak.finalize (sponge s.mem (sp+232))) 0 n := by
  have lo := e.lo
  have hi := e.hi
  have small : 0x230000 ≤ bssEnd := by decide
  have ra : z.afterFinish < 2^47 := by have := b.bound;unfold H.afterFinish;omega
  refine bind (b.call s sp pc r4 (by omega) hi (e.wr (by omega) (by omega))) ?_
  rintro t tp rt ⟨t4,t7,t6,t2,mt⟩
  have ft : MemFrame s.mem t.mem [(sp-8,sp-8+8)] := by rw [mt];exact memFrame_writeLE' _ _ _ _
  have et := e.pass ft
  refine (finish_any t sp (sp+232) p n z.afterFinish tp t4 (t7.trans r15) (t6.trans r14) (t2.trans r3)
    (by rw [mt,readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]) ra
    (by omega) (by omega) (by omega) (by omega) (.inr hp) (by omega)
    (et.wr (by omega) (by omega)) (et.wr (by omega) (by omega)) (by rw [ft.accessible];exact hw)
    (by rw [ft.readLE _ _ (by simp;omega)];exact pos) (g.frame ft rt (by simp;omega)).data).mono ?_
  rintro u ⟨u4,_,fu,eq⟩
  rw [sponge_frame ft _ (by simp;omega)] at eq
  exact ⟨u4,ft.trans fu (by simp [hashWrites];intros;omega),eq⟩

end HMsg
end HarnessX86.Process
