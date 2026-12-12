import Bridge.Memory.Write
open Sail Sail.ConcurrencyInterfaceV1 Armv9Bridge Armv9Bridge.Functions Register RpqBinary
namespace Bridge.Mem
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

/-- A common frame lemma for the register file updates made by a memory step. -/
private def slot : Register → Nat
  | R0 => 0 | R1 => 1 | R2 => 2 | R3 => 3 | R4 => 4 | R5 => 5
  | R6 => 6 | R7 => 7 | R8 => 8 | R9 => 9 | R10 => 10 | R11 => 11
  | R12 => 12 | R13 => 13 | R14 => 14 | R15 => 15 | R16 => 16 | R17 => 17
  | R18 => 18 | R19 => 19 | R20 => 20 | R21 => 21 | R22 => 22 | R23 => 23
  | R24 => 24 | R25 => 25 | R26 => 26 | R27 => 27 | R28 => 28 | R29 => 29 | R30 => 30
  | _Z => 31 | SEE => 32 | __BranchTaken => 33 | _PC => 34 | _ => 35

def set (st : St) (k : Register) (v : RegisterType k) : St :=
  {st with regs := st.regs.insert k v}

variable {st : St} {s : S} {n : Nat} {D : Bytes}

private theorem idx (n : Nat) (hn : n < 31) : slot (gprReg n) = n := by
  iterate 31 (rcases n with _ | n; · rfl)
  omega

private theorem other {k : Register} (v : RegisterType k) {r : Register}
    (h : slot k ≠ slot r) : (set st k v).regs.get? r = st.regs.get? r := by
  have hne : k ≠ r := fun e => h (congrArg slot e)
  simp [set, Std.ExtDHashMap.get?_insert, hne]

private theorem rest {k : Register} (v : RegisterType k)
    (h : slot k < 35) (r : Register) (hr : slot r = 35) :
    (set st k v).regs.get? r = st.regs.get? r := other v (by omega)

private theorem Env.set {k : Register} (e : Env st) (v : RegisterType k)
    (h : slot k < 35) : Env (Mem.set st k v) := by
  obtain ⟨⟨f,s,c1,c2,c3,s1,s2,s3,z1,z2,z3,m⟩,sp,t,u,a,b,⟨p, hp,hel,hw,hs⟩⟩ := e
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,p,?_,hel,hw,hs⟩
  all_goals rw [rest v h _ rfl]; assumption

private theorem gs {k : Register} (v : RegisterType k) (i : Nat) (hi : i < 31)
    (h : slot k ≠ i) : gprVal (set st k v) i = gprVal st i := by
  iterate 31 (rcases i with _ | i; · exact other _ h)
  omega

private theorem gtype (n : Nat) (hn : n < 31) : W64 = RegisterType (gprReg n) := by
  iterate 31 (rcases n with _ | n; · rfl)
  omega

def putX (st : St) (n : Nat) (hn : n < 31) (v : W64) :=
  set st (gprReg n) (cast (gtype n hn) v)

private theorem putSelf (n : Nat) (hn : n < 31) (v : W64) :
    gprVal (putX st n hn v) n = some v := by
  iterate 31 (rcases n with _ | n; · exact Std.ExtDHashMap.get?_insert_self)
  omega

private theorem writeR (n : Nat) (hn : n < 31) (v : W64) :
    write_gpr n v st = .ok () (putX st n hn v) := by
  iterate 31 (rcases n with _ | n; · rfl)
  omega

private theorem getR (h : Rel s st) (n : Nat) (hn : n < 31) :
    read_gpr n st = .ok (s.r n) st := by
  have hr := h.r n hn
  iterate 31 (rcases n with _ | n; · simp [gprVal] at hr; simp [read_gpr, PreSail.readReg, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      pure, EStateM.pure, hr])
  omega

theorem getX64 (h : Rel s st) (n : Nat) (hn : n < 31) :
    X_read n 64 st = .ok (s.r n) st := by
  have hi : (n : Int) ≤ 31 := by omega
  have he : (n : Int) ≠ 31 := by omega
  simp [X_read, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure, hi, he, get_R, getR h n hn,
    Sail.BitVec.extractLsb, BitVec.extractLsb]

theorem getX32 (h : Rel s st) (n : Nat) (hn : n < 31) :
    X_read n 32 st = .ok ((s.r n).setWidth 32) st := by
  have hi : (n : Int) ≤ 31 := by omega
  have he : (n : Int) ≠ 31 := by omega
  simp [X_read, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure, hi, he, get_R, getR h n hn,
    Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]

theorem setX64 (st : St) (n : Nat) (hn : n < 31) (v : W64) :
    X_set n 64 v st = .ok () (putX st n hn v) := by
  have hi : (n : Int) ≤ 31 := by omega
  have he : (n : Int) ≠ 31 := by omega
  simp [X_set, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure, hi, he, set_R, writeR n hn,
    Sail.BitVec.zeroExtend]

theorem setX32 (st : St) (n : Nat) (hn : n < 31) (v : W32) :
    X_set n 32 v st = .ok () (putX st n hn (v.setWidth 64)) := by
  have hi : (n : Int) ≤ 31 := by omega
  have he : (n : Int) ≠ 31 := by omega
  simp [X_set, PreSail.sail_assert, bind, EStateM.bind, pure, EStateM.pure, hi, he, set_R, writeR n hn,
    Sail.BitVec.zeroExtend]

/-- Invariant between the decoder's SEE write and the PC increment. -/
structure Match (D : Bytes) (s : S) (st : St) : Prop where
  rel : Rel s st
  env : Env st
  vec : QRel s st
  mem : Coherent s.mem st.mem D
  bt : st.regs.get? __BranchTaken = some false

private theorem ps_frame {k : Register} (h : Rel s st) (v : RegisterType k) (hk : slot k < 35) :
    ∃ ps : ProcState, (set st k v).regs.get? PSTATE = some ps ∧ ps.N = setFlag s.n ∧
      ps.Z = setFlag s.z ∧ ps.C = setFlag s.c ∧ ps.V = setFlag s.v ∧ ps.SP = 0#1 ∧ ps.EL = 0#2 := by
  rw [show (set st k v).regs.get? PSTATE = st.regs.get? PSTATE from rest v hk _ rfl]
  exact h.ps

theorem Match.put (h : Match D s st) (n : Nat) (hn : n < 31) (v : W64) :
    Match D (setX s n v) (putX st n hn v) := by
  have hidx := idx n hn
  have hlt : slot (gprReg n) < 35 := by omega
  let val : RegisterType (gprReg n) := cast (gtype n hn) v
  simp only [setX, ite_eq_right (show n ≠ 31 by omega)]
  refine ⟨⟨?_, ?_, ?_, ps_frame h.rel val hlt, ?_, false, ?_⟩, h.env.set val hlt,
    ?_, h.mem, ?_⟩
  · intro i hi
    by_cases hi' : i = n
    · subst i; simp only [upd, ite_true]; exact putSelf n hn v
    · rw [show gprVal (putX st n hn v) i = gprVal st i from gs val i hi (by omega)]
      simpa [upd, hi'] using h.rel.r i hi
  · exact (rest val hlt SP_EL0 rfl).trans h.rel.sp
  · exact (other val (r := _PC) (by change slot (gprReg n) ≠ 34; omega)).trans h.rel.pc
  · obtain ⟨x,hx⟩ := h.rel.see
    exact ⟨x,(other val (r := SEE) (by change slot (gprReg n) ≠ 32; omega)).trans hx⟩
  · exact (other val (r := __BranchTaken) (by change slot (gprReg n) ≠ 33; omega)).trans h.bt
  · obtain ⟨z,hz,hq⟩ := h.vec
    exact ⟨z,(other val (r := _Z) (by change slot (gprReg n) ≠ 31; omega)).trans hz,hq⟩
  · exact (other val (r := __BranchTaken) (by change slot (gprReg n) ≠ 33; omega)).trans h.bt

theorem Match.putV (h : Match D s st) (n : Nat) (hn : n < 32) (v : BitVec 128) :
    ∃ t, V_set n 128 v st = .ok () t ∧ Match D {s with q := upd s.q n v} t := by
  obtain ⟨z,hz,hq⟩ := h.vec
  obtain ⟨ps,hps,hel,_,_⟩ := h.env.ps
  let z' := putQ z n v
  obtain ⟨x,hx⟩ := h.rel.see
  refine ⟨set st _Z z', setV st ps h.env.fp hps hel z hz n (by omega) v,
    ⟨?_,?_,?_,ps_frame (k := _Z) h.rel z' (by decide), ⟨x, ?_⟩, false, ?_⟩, h.env.set (k := _Z) z' (by decide),
    ⟨z',Std.ExtDHashMap.get?_insert_self,put_rel s z hq n hn v⟩, h.mem, ?_⟩
  · intro i hi; exact (gs (k := _Z) z' i hi (by change 31 ≠ i; omega)).trans (h.rel.r i hi)
  · exact (other (k := _Z) z' (r := SP_EL0) (by decide)).trans h.rel.sp
  · exact (other (k := _Z) z' (r := _PC) (by decide)).trans h.rel.pc
  · exact (other (k := _Z) z' (r := SEE) (by decide)).trans hx
  · exact (other (k := _Z) z' (r := __BranchTaken) (by decide)).trans h.bt
  · exact (other (k := _Z) z' (r := __BranchTaken) (by decide)).trans h.bt

theorem Match.write (h : Match D s st) {m : RpqBinary.Mem} {μ : Bytes}
    (c : Coherent m μ D) : Match D {s with mem := m} {st with mem := μ} := by
  have hr (i : Nat) (hi : i < 31) : gprVal {st with mem := μ} i = some (s.r i) := by
    have := h.rel.r i hi
    unfold gprVal at *
    exact this
  exact ⟨⟨hr,h.rel.sp,h.rel.pc,h.rel.ps,h.rel.see,h.rel.bt⟩,h.env.withMem μ,
    h.vec,c,h.bt⟩

def init (st : St) : St := set (set st SEE (-1)) __BranchTaken false
def start (st : St) (see : Int) : St := set (init st) SEE see

theorem beginStep (h : Rel s st) (e : Env st) (v : QRel s st)
    (c : Coherent s.mem st.mem D) (j : Int) : Match D s (start st j) := by
  have he := ((e.set (k := SEE) (-1) (by decide)).set (k := __BranchTaken) false (by decide)).set
    (k := SEE) j (by decide)
  have hbt : (start st j).regs.get? __BranchTaken = some false := by
    simp [start, init, set, Std.ExtDHashMap.get?_insert]
  refine ⟨⟨?_,?_,?_,?_,⟨j,Std.ExtDHashMap.get?_insert_self⟩,false,hbt⟩,he,?_,c,hbt⟩
  · intro i hi
    have ht : slot SEE ≠ i := by change 32 ≠ i; omega
    have hb : slot __BranchTaken ≠ i := by change 33 ≠ i; omega
    unfold start init
    rw [gs _ i hi ht, gs _ i hi hb, gs _ i hi ht]; exact h.r i hi
  · simp [start, init, set, Std.ExtDHashMap.get?_insert,h.sp]
  · simp [start, init, set, Std.ExtDHashMap.get?_insert,h.pc]
  · obtain ⟨p,hp,hn⟩ := h.ps
    exact ⟨p,by simp [start, init, set, Std.ExtDHashMap.get?_insert,hp],hn⟩
  · obtain ⟨z,hz,hq⟩ := v
    exact ⟨z,by simp [start, init, set, Std.ExtDHashMap.get?_insert,hz],hq⟩

theorem Match.inc (h : Match D s st) : Match D (next s) (set st _PC (s.pc + 4)) := by
  obtain ⟨x,hx⟩ := h.rel.see
  let v := s.pc + 4
  have hb : (set st _PC v).regs.get? __BranchTaken = some false := by
    simp [set,Std.ExtDHashMap.get?_insert,h.bt]
  refine ⟨⟨?_,?_,Std.ExtDHashMap.get?_insert_self,ps_frame (k := _PC) h.rel v (by decide),
    ⟨x,?_⟩,false,hb⟩,h.env.set (k := _PC) v (by decide),?_,h.mem,hb⟩
  · intro i hi
    exact (gs (k := _PC) v i hi (by change 34 ≠ i; omega)).trans (h.rel.r i hi)
  · exact (other (k := _PC) v (r := SP_EL0) (by decide)).trans h.rel.sp
  · exact (other (k := _PC) v (r := SEE) (by decide)).trans hx
  · obtain ⟨z,hz,hq⟩ := h.vec
    exact ⟨z,(other (k := _PC) v (r := _Z) (by decide)).trans hz,hq⟩

end Bridge.Mem
