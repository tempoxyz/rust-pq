/- Algorithm 18 for each of the six SHA-2 selectors. The observable
result covers both writes, not just the two in-memory key arrays. -/
import HarnessX86.GRoot
import HarnessX86.GSmall
import HarnessX86.GStart
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Gen
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open K (src highFirst lowFirst KeyArrays rootBytes)
variable {pk prf sk : Bytes} {p : Spec.Params} {m' : Memory}
variable {k : Variant} {r : Row}

theorem code0 : Code r0 := ⟨shape16,valid0,api0,start16,store16,ret0,pub16⟩
theorem code1 : Code r1 := ⟨shape16,valid1,api1,start16,store16,ret1,pub16⟩
theorem code2 : Code r2 := ⟨shape24,valid2,api2,start24,store24,ret2,pub24⟩
theorem code3 : Code r3 := ⟨shape24,valid3,api3,start24,store24,ret3,pub24⟩
theorem code4 : Code r4 := ⟨shape32,valid4,api4,start32,store32,ret4,pub32⟩
theorem code5 : Code r5 := ⟨shape32,valid5,api5,start32,store32,ret5,pub32⟩

theorem Code.toWrite (c : Code r) (e : Space r.k sp s.mem) (data : Data r.k s.mem sk prf pk)
    (pc : s.rip = BitVec.ofNat 64 (target r.id)) (op : s.regs 0 = 0)
    (size : s.regs 1 = BitVec.ofNat 64 (3*r.k.n)) (s4 : s.regs 4 = BitVec.ofNat 64 (sp+r.k.gap)) :
    ReachesRet image 0x205900 s fun t =>
      t.regs 4 = BitVec.ofNat 64 (sp+r.k.gap-8) ∧ t.regs 7 = BitVec.ofNat 64 (sp+r.k.gap) ∧
      t.regs 6 = BitVec.ofNat 64 (4*r.k.n) ∧ t.regs 14 = BitVec.ofNat 64 (sp+r.k.gap+128) ∧
      t.mem.readLE (sp+r.k.gap-8) 8 = r.k.written ∧ KeyArrays r.p (sp+r.k.gap) t.mem sk prf pk ∧
      t.mem.accessible (sp+r.k.gap-16) 208 true := by
  have low := e.lo
  have hi := e.hi
  have n := c.shape.size
  have l := c.shape.slots
  have g := c.shape.gap
  have len : r.p.n = r.k.n := c.row.hn
  refine Process.chain (c.run e data pc op size s4) ?_
  rintro t pt ⟨t4,ot,et,par,b⟩
  refine Process.chain (c.store t sp pt t4 ot (by omega) hi (et.wr (by omega) (by omega)) et.input) ?_
  rintro u pu ⟨u4,mu⟩
  obtain ⟨keysOut,fu⟩ := arrays c.shape c.row par b mu
  have ht : src+96 ≤ sp := by unfold bssEnd inputBase inputSize at low;unfold src;omega
  have a := par.pass c.shape fu (by simp <;> omega) (by simp <;> omega)
  refine (c.ret u sp pu u4 hi (by rw [fu.accessible];exact et.wr (by omega) (by omega))
    a.b a.c a.ra a.ret).mono ?_
  rintro v ⟨v4,v7,v6,v14,mv⟩
  rw [mv]
  have hr := c.shape.live
  refine ⟨v4,v7,v6,v14,by rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)],?_,?_⟩
  · unfold KeyArrays at keysOut ⊢
    rw [out_stable _ _ _ _ _ _ (by omega),out_stable _ _ _ _ _ _ (by omega)]
    exact keysOut
  · rw [accessible_writeLE,fu.accessible]
    exact et.wr (by omega) (by omega)

theorem Code.elf {r : Row} (c : Code r) : KeygenCorrect r.id r.p := by
  intro sk prf pk a b d keysOut boot hb
  have sz := c.shape.size
  have len : r.p.n = r.k.n := c.row.hn
  have id := c.row.id
  have sel : (BitVec.ofNat 8 r.id).toNat = r.id := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine dispatch boot hb 0 (BitVec.ofNat 8 r.id) (sk ++ prf ++ pk) _ 0
    (by simp [a,b,d,inputSize];omega) (by rw [sel];exact id) ?_
  intro s h
  obtain ⟨sp,e,s4⟩ := space c.shape hb h
  have data := inputs c.shape sk prf pk (a.trans len) (b.trans len) (d.trans len) h
  have lo : 16 ≤ sp+r.k.gap := by have := e.lo;omega
  have hi := e.hi
  have wh := c.shape.live.2.2
  refine Process.via (c.toWrite e data (by rw [← sel];exact h.pc) h.opReg
    (by rw [h.lenReg,List.length_append,List.length_append,a,b,d,len,
      show r.k.n+r.k.n+r.k.n=3*r.k.n by omega]) s4) ?_
  rintro t pt ⟨t4,t7,t6,t14,ra,⟨key,pub⟩,stack⟩
  rw [len] at key pub
  refine writeAll t (sp+r.k.gap) _ _ _ _ _ 0 pt t4 t7 t6 (by omega) (by omega) lo (by omega)
    (accessible_mono _ stack (by omega) (by omega)) ra wh (by omega) (by omega)
    (accessible_read_of_write _ (accessible_mono _ stack (by omega) (by omega))) key ?_
  intro u pu u4 sv f
  refine Process.via (c.publicKey u _ pu u4 (sv.r14.trans t14)) ?_
  rintro v pv ⟨v4,v7,v6,mv⟩
  have h' := (f.accessible _ _ _).trans stack
  exact lastWrite v _ _ _ _ pv v4 v7 v6 (by omega) (by omega) lo (by omega)
    (by rw [mv];exact accessible_mono _ h' (by omega) (by omega)) (by omega) (by omega)
    (by rw [mv];exact accessible_read_of_write _ (accessible_mono _ h' (by omega) (by omega)))
    (by rw [mv,bytes_frame f _ _ (by simp <;> omega)];exact pub)

end Sha.Gen

theorem keygen_sha2_128s : KeygenCorrect 0 Spec.sha2_128s := Sha.Gen.code0.elf

theorem keygen_sha2_128f : KeygenCorrect 1 Spec.sha2_128f := Sha.Gen.code1.elf

theorem keygen_sha2_192s : KeygenCorrect 2 Spec.sha2_192s := Sha.Gen.code2.elf

theorem keygen_sha2_192f : KeygenCorrect 3 Spec.sha2_192f := Sha.Gen.code3.elf

theorem keygen_sha2_256s : KeygenCorrect 4 Spec.sha2_256s := Sha.Gen.code4.elf

theorem keygen_sha2_256f : KeygenCorrect 5 Spec.sha2_256f := Sha.Gen.code5.elf

end HarnessX86.Process
