import HarnessX86.VectorRun
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Arena
variable {s t u : State} {m uM : Memory} {sp cap old ptr off d ret : Nat} {k : Kind}

theorem out_take (m : Memory) (a k n : Nat) (h : k ≤ n) :
    outBytes m a k = (outBytes m a n).take k := by
  have e := out_join m a k (n-k)
  rw [Nat.add_sub_of_le h] at e
  rw [e,List.take_append_of_le_length (by simp [out_len]),List.take_of_length_le (by simp [out_len])]

theorem out_drop (m : Memory) (a k n : Nat) (h : k ≤ n) :
    outBytes m (a+k) (n-k) = (outBytes m a n).drop k := by
  have e := out_join m a k (n-k)
  rw [Nat.add_sub_of_le h] at e
  rw [e,List.drop_append_of_le_length (by simp [out_len]),List.drop_of_length_le (by simp [out_len]),List.nil_append]

/-- A live Rust byte vector, with its header on the caller's stack and
the initialized prefix in the previously allocated portion of the arena. -/
structure Vec (m : Memory) (d ptr cap off : Nat) (data : Bytes) : Prop where
  head : m.readLE d 8 = cap
  pointer : m.readLE (d+8) 8 = ptr
  len : m.readLE (d+16) 8 = data.length
  value : outBytes m ptr data.length = data
  fits : data.length ≤ cap
  addr : ptr < 2^47
  prior : 0 < cap → base ≤ ptr ∧ ptr+cap ≤ base+off

variable {xs ys : Bytes} {n : Nat}

theorem Vec.frame (v : Vec m d ptr cap off xs) (f : MemFrame m uM rs)
    (a : Outside d 24 rs) (b : Outside ptr xs.length rs) : Vec uM d ptr cap off xs :=
  ⟨(f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.head,
   (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.pointer,
   (f.readLE _ _ (a.of_sub (by omega) (by omega))).trans v.len,
   (bytes_frame f _ _ b).trans v.value,v.fits,v.addr,v.prior⟩

theorem Vec.right (v : Vec m d ptr cap off xs) (e : Pool m off) (h : 0 < cap) :
    base ≤ ptr ∧ ptr+cap ≤ base+off ∧ ptr+cap ≤ cursor := by
  have f := e.free
  have b := v.prior h
  have : base+limit = cursor := by decide
  omega

def updated (sp d ptr n : Nat) :=
  [(sp-120,sp),(d,d+16),(cursor,cursor+8),(ptr,ptr+n)]

theorem grow (s : State) (q : Method) (sp d ptr old len plus off ret : Nat) (xs : Bytes)
    (kind : q = .one8 ∨ q = .reserve8)
    (pc : s.rip = BitVec.ofNat 64 q.entry) (h4 : s.regs 4 = BitVec.ofNat 64 (sp-8))
    (h7 : s.regs 7 = BitVec.ofNat 64 d) (a : q.args s len plus)
    (p : Pool s.mem off) (v : Vec s.mem d ptr old off xs)
    (lo : bssEnd+120 ≤ sp) (hi : sp ≤ d) (top : d+24 ≤ 2^47)
    (hw : s.mem.accessible (sp-120) 120 true) (hd : s.mem.accessible d 24 true)
    (hr : ret < 2^47) (ra : s.mem.readLE (sp-8) 8 = ret)
    (budget : off+q.alloc old (len+plus) ≤ limit) :
    let cap := q.alloc old (len+plus)
    ReachesRet image (BitVec.ofNat 64 ret) s fun t =>
      t.regs 4 = BitVec.ofNat 64 sp ∧ saved s t ∧ Pool t.mem (off+cap) ∧
      MemFrame s.mem t.mem (updated sp d (base+off) old) ∧
      Vec t.mem d (base+off) cap (off+cap) xs := by
  intro cap
  have h : q.frame ≤ 64 ∧ 48 ≤ q.frame := by rcases kind with rfl|rfl <;> decide
  have em : q.kind.endOff off cap = off+cap := by
    rcases kind with rfl|rfl <;> simp [Kind.endOff,Kind.fresh,Kind.bytes]
  have ef : q.kind.fresh off = base+off := by rcases kind with rfl|rfl <;> rfl
  have eo : q.kind.bytes old = old := by rcases kind with rfl|rfl <;> rfl
  let b := sp-q.frame
  have plusF : b+q.frame = sp := by unfold b;omega
  have spB : b+q.frame-8 = sp-8 := by rw [plusF]
  have e : Method.Space q b d ptr old cap off s.mem := by
    refine ⟨p,by omega,by omega,accessible_mono _ hw (by omega) (by omega),by omega,
      by omega,accessible_mono _ hd (by omega) (by omega),v.addr,?_,?_⟩
    · rw [em];exact budget
    · rw [eo];exact v.prior
  refine (q.run s b d ptr old len plus off ret e pc (by rw [spB,h4]) h7 a v.head v.pointer
    hr (by rw [spB,ra])).mono ?_
  intro t r
  have w := r.frame
  unfold Method.footprint at w
  rw [ef,eo] at w
  have f : MemFrame s.mem t.mem (updated sp d (base+off) old) :=
    w.mono (by simp [updated];intros;omega)
  have tpool : Pool t.mem (off+cap) := em ▸ r.pool
  have cl : old ≤ cap := by unfold cap Method.alloc;omega
  have edge : base+off+old ≤ cursor := by
    have : base+limit = cursor := by decide
    have bd : off+cap ≤ limit := budget
    omega
  have bot : cursor+8 ≤ bssEnd := by decide
  have hi47 : cursor < 2^47 := by decide
  have data := r.data
  rw [ef,eo] at data
  have vx := v.fits
  refine ⟨r.stack.trans (by rw [plusF]),r.regs,tpool,f,r.count,r.pointer.trans ef,
    (f.readLE _ _ (by simp [updated];omega)).trans v.len,?_,by omega,by omega,fun _ => by omega⟩
  rw [out_take _ _ _ old vx,data,← out_take _ _ _ _ vx,v.value]

end Arena
end HarnessX86.Process
