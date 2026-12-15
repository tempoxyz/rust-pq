import HarnessX86.VectorReturn
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

namespace Method
variable {q : Method} {len plus : Nat}

theorem setup (q : Method) :
    q.savedAt+8*q.pushes.length+8 = q.frame ∧ q.buffer+24 = q.savedAt ∧
    q.buffer ≤ 8 ∧ q.after < 2^47 ∧ 0 < q.minCap := by cases q <;> decide

structure Impl (q : Method) : Prop where
  enter : q.Open
  grow : Code q.kind
  install : q.Install
  close : q.Close

theorem impl (q : Method) : Impl q := by
  cases q
  · exact ⟨open_one8,fast,install_one8,close_one8⟩
  · exact ⟨open_one32,word,install_one32,close_one32⟩
  · exact ⟨open_reserve8,byte,install_reserve8,close_reserve8⟩
  · exact ⟨open_reserve32,word,install_reserve32,close_reserve32⟩

structure Space (q : Method) (sp d ptr old cap off : Nat) (m : Memory) : Prop where
  pool : Pool m off
  lo : bssEnd+56 ≤ sp
  hi : sp+q.frame ≤ 2^47
  stack : m.accessible (sp-56) (56+q.frame) true
  below : sp+q.frame ≤ d
  top : d+16 ≤ 2^47
  writable : m.accessible d 16 true
  hp : ptr < 2^47
  fits : q.kind.endOff off cap ≤ limit
  prior : 0 < old → base ≤ ptr ∧ ptr+q.kind.bytes old ≤ base+off

theorem Space.before (e : Space q sp d ptr old cap off s.mem)
    (h : cap = q.alloc old (len+plus)) (m : t.mem = q.launch s sp) :
    Arena.Space q.kind (sp-48) (sp+q.buffer) ptr old cap off t.mem ∧
    slots s t.mem (sp+q.savedAt) q.pushes ∧ t.mem.readLE (sp-8) 8 = q.after ∧
    MemFrame s.mem t.mem [(sp-8,sp+q.frame-8)] := by
  obtain ⟨a,b,_,l,p⟩ := setup q
  have lo := e.lo
  have hi := e.hi
  have low : cursor+8 ≤ bssEnd := by decide
  have c : 0x227da0+8 ≤ cursor := by decide
  rw [m,launch]
  have sf := spill_frame s (sp+q.savedAt) q.pushes
  have f := memFrame_writeLE' (spill s (sp+q.savedAt) q.pushes) (sp-8) 8 q.after
  have both := sf.trans f (rs'' := [(sp-8,sp+q.frame-8)]) (by simp;intros;omega)
  refine ⟨?_,(spill_ok s (sp+q.savedAt) q.pushes).frame f (by simp;omega),?_,both⟩
  · refine ⟨e.pool.pass both (by simp;omega) (by simp;omega),by omega,by omega,
      ?_,by omega,by omega,?_,?_,?_,e.fits,e.prior⟩
    · rw [both.accessible];exact accessible_mono _ e.stack (by omega) (by omega)
    · rw [both.accessible];exact accessible_mono _ e.stack (by omega) (by omega)
    · rw [h,alloc];omega
    · rw [h,alloc];omega
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

def footprint (q : Method) (sp d old off : Nat) :=
  [(sp-56,sp+q.frame-8),(d,d+16),(cursor,cursor+8),
    (q.kind.fresh off,q.kind.fresh off+q.kind.bytes old)]

structure Post (q : Method) (s : State) (sp d ptr old cap off : Nat) (u : State) : Prop where
  stack : u.regs 4 = BitVec.ofNat 64 (sp+q.frame)
  regs : saved s u
  pool : Pool u.mem (q.kind.endOff off cap)
  frame : MemFrame s.mem u.mem (q.footprint sp d old off)
  count : u.mem.readLE d 8 = cap
  pointer : u.mem.readLE (d+8) 8 = q.kind.fresh off
  data : outBytes u.mem (q.kind.fresh off) (q.kind.bytes old) = outBytes s.mem ptr (q.kind.bytes old)

theorem installed (m : Memory) (d p c : Nat) (hp : p < 2^47) (hc : c ≤ limit) :
    MemFrame m (header m d p c) [(d,d+16)] ∧
    (header m d p c).readLE d 8 = c ∧ (header m d p c).readLE (d+8) 8 = p := by
  unfold header;unfold limit at hc
  refine ⟨?_,?_,?_⟩
  · repeat apply memFrame_write_in _ _ _ _ (by simp;intros;omega)
    exact MemFrame.refl _ _
  · rw [readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]
  · rw [readLE_writeLE_disjoint _ _ (by omega),readLE_writeLE_self,Nat.mod_eq_of_lt (by omega)]

end Method

end Arena
end HarnessX86.Process
