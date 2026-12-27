import HarnessX86.BFill
import HarnessX86.BPost
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace BaseB
open Arena
variable {q : Site} {z : Args} {s t u : State} {m m1 m2 : Memory} {rs : List (Nat × Nat)}
  {sp p a k n b i x j ptr cap off origin : Nat} {md : Bytes} {ds : List Nat}

def area (q : Site) (sp origin : Nat) :=
  [(sp-120,sp),(sp+q.d,sp+q.d+24),(Arena.base+origin,cursor+8)]

def apart (q : Site) (a n : Nat) := a+n ≤ q.d ∨ q.d+24 ≤ a

structure Layout (q : Site) : Prop where
  d : q.d+24 ≤ q.extent
  ret : q.resume < 2^47
  a : apart q q.widthAt q.widthN
  mask : apart q q.maskAt 4
  src : apart q q.sourceAt 8
  len : apart q q.lenAt 8
  k : apart q q.countAt 8

instance : Decidable (apart q a n) := by unfold apart;infer_instance

theorem layoutShaSign16 : Layout shaSign16 := by constructor <;> decide
theorem layoutShaSign24 : Layout shaSign24 := by constructor <;> decide
theorem layoutShaSign32 : Layout shaSign32 := by constructor <;> decide
theorem layoutShaRec16 : Layout shaRec16 := by constructor <;> decide
theorem layoutShaRec24 : Layout shaRec24 := by constructor <;> decide
theorem layoutShaRec32 : Layout shaRec32 := by constructor <;> decide
theorem layoutSign16 : Layout sign16 := by constructor <;> decide
theorem layoutSign24 : Layout sign24 := by constructor <;> decide
theorem layoutSign32 : Layout sign32 := by constructor <;> decide
theorem layoutRec16 : Layout rec16 := by constructor <;> decide
theorem layoutRec24 : Layout rec24 := by constructor <;> decide
theorem layoutRec32 : Layout rec32 := by constructor <;> decide

structure Live (q : Site) (z : Args) (m : Memory) (md : Bytes) (origin off : Nat) : Prop extends Bounds q z m md where
  lo : bssEnd+120 ≤ z.sp
  stack : m.accessible (z.sp-120) 120 true
  pool : Pool m off
  away : z.md+z.len ≤ Arena.base+origin ∨ cursor+8 ≤ z.md ∧ z.md+z.len ≤ z.sp-120 ∨
    z.sp+q.d+24 ≤ z.md ∨ z.sp ≤ z.md ∧ z.md+z.len ≤ z.sp+q.d

structure Storage (q : Site) (z : Args) (m : Memory) (origin ptr cap off : Nat) (ds : List Nat) : Prop where
  vec : Words m (z.sp+q.d) ptr cap off ds
  reserve : Digits.Limit origin ptr cap off

theorem bot : 0x227da0+8 ≤ Arena.base ∧ Arena.base ≤ cursor ∧ cursor+8 ≤ bssEnd := by decide

theorem Spill.pass (h : Spill q z m) (g : Layout q) (lo : bssEnd+120 ≤ z.sp)
    (f : MemFrame m m1 (area q z.sp origin)) : Spill q z m1 := by
  have endAt := bot.2.2
  have out : ∀ a n, apart q a n → m1.readLE (z.sp+a) n = m.readLE (z.sp+a) n := by
    intro a n sep
    unfold apart at sep
    exact f.readLE _ _ (by simp [area];omega)
  exact ⟨(out _ _ g.a).trans h.a,fun he => (out _ _ g.mask).trans (h.mask he),
    fun he => (out _ _ g.src).trans (h.src he),(out _ _ g.len).trans h.len,(out _ _ g.k).trans h.k⟩

theorem Live.pass (h : Live q z m md origin off) (g : Layout q) (f : MemFrame m m1 (area q z.sp origin)) (le : origin ≤ off)
    {last : Nat} (pl : Pool m1 last) : Live q z m1 md origin last := by
  have lo := h.lo
  have bot := bot.2.2
  have eq : Arena.base+limit=cursor := rfl
  have away := h.away
  have bound := h.pool.free

  refine ⟨⟨h.valid,h.short,h.spill.pass g lo f,h.top,(f.accessible _ _ _).trans h.wr,
    (f.accessible _ _ _).trans h.read,(bytes_frame f _ _ ?_).trans h.src⟩,lo,(f.accessible _ _ _).trans h.stack,pl,h.away⟩
  simp [area];omega

theorem Live.vec (h : Live q z m md origin off) (g : Layout q) :
    m.accessible (z.sp+q.d) 24 true :=
  accessible_mono _ h.wr (by omega) (by have := g.d;omega)

theorem Storage.push (v : Storage q z m origin ptr cap off ds)
    (pool : Pool m off) (lo : bssEnd+120 ≤ z.sp) (fit : ds.length < cap) (hx : x < 2^32) :
    let u := pushWord m (z.sp+q.d) ptr ds.length x
    Storage q z u origin ptr cap off (ds++[x]) ∧ Pool u off ∧ MemFrame m u (area q z.sp origin) := by
  intro u
  have p := v.reserve.baseOk (by omega)
  obtain ⟨got,_,endAt⟩ := bot
  have b := v.vec.right pool (by omega)
  have f : MemFrame m u [(z.sp+q.d+16,z.sp+q.d+16+8),(ptr+4*ds.length,ptr+4*ds.length+4)] := by
    unfold u pushWord
    exact (memFrame_writeLE' _ _ _ _).trans (memFrame_writeLE' _ _ _ _) (by simp;intros;omega)
  exact ⟨⟨v.vec.push pool (by omega) fit hx,v.reserve⟩,pool.pass f (by simp;omega) (by simp;omega),
    f.mono (by simp [area];intros;omega)⟩

end BaseB
end HarnessX86.Process
