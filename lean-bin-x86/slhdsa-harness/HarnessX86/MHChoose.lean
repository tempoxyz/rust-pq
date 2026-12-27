import HarnessX86.MHNarrow
import HarnessX86.MHWidePath
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Message
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
variable {j cap newCap credit old total used prev rest add len0 cost last : Nat}
  {msg pk sk : Bytes}

open Sha.Stream (width sha)
variable {seed want pos len0 last0 cap0 : Nat} {r root : Bytes}
variable {q : Config} {z : Args} {inner : Bool}

def Choice (q : Config) := ∀ (s : State) (z : Args),
    s.rip=BitVec.ofNat 64 q.choose → s.regs 13=BitVec.ofNat 64 z.len → z.len≤1048580 →
    ReachesRet image (BitVec.ofNat 64 (if z.len<q.cut then q.short else q.long)) s fun t =>
      t.regs=s.regs ∧ t.mem=s.mem

local macro "mh_choose " q:term " to " small:term ", " large:term : tactic => `(tactic| (
  intro s z pc h13 sz
  simp [$q:term] at pc ⊢
  janus64_run until [$small,$large]
  all_goals
    by_cases test : z.len<($q:term).cut
    all_goals
      simp only [$q:term] at test
      first | (exfalso;omega) | (simp only [test,ite_true,ite_false];exact ReachesRet.done rfl ⟨rfl,rfl⟩) | (exact ⟨rfl,rfl⟩)))

theorem choice16 : Choice c16 := by mh_choose c16 to 0x2085f9, 0x20826f
theorem choice24 : Choice c24 := by mh_choose c24 to 0x20e41c, 0x20e2ff
theorem choice32 : Choice c32 := by mh_choose c32 to 0x214abe, 0x2149b2

theorem choice (h : Real q) : Choice q := by
  rcases h with rfl|rfl|rfl;exact choice16;exact choice24;exact choice32

def continued (q : Config) (z : Args) (s : State) (small : Bool) :=
  s.regs 4=BitVec.ofNat 64 z.sp ∧ s.regs 15=BitVec.ofNat 64 (2*q.n) ∧
    (small=true → q.wide=true → s.regs 14=BitVec.ofNat 64 z.d)

def computed (q : Config) (z : Args) (s0 s t : State) (small : Bool) :=
  continued q z t small ∧ MemFrame s.mem t.mem (changes q z) ∧ Book q z s0 t.mem ∧ Pair q z t.mem ∧
  (∃ off,z.start q≤off ∧ off≤z.start q+1520 ∧ Pool t.mem off) ∧
  outBytes t.mem (z.sp+q.dig) (width q.wide)=z.inner q

theorem path (h : Real q) (e : Env q z s.mem) (p : Pool s.mem (z.start q))
    (pc : s.rip=BitVec.ofNat 64 q.choose) (h4 : s.regs 4=BitVec.ofNat 64 z.sp)
    (r : armed q z true s) (b : Book q z s0 s.mem) (v : Pair q z s.mem) :
    ReachesRet image (BitVec.ofNat 64 (if z.len<q.cut then q.raw else q.back)) s fun u =>
      computed q z s0 s u (decide (z.len<q.cut)) := by
  have l := h.layout
  have fr := l.frame
  have lo := e.space.low
  have rb := e.room
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine chain (choice h s z pc r.1.2.2.2 e.len.2) ?_
  rintro t tp ⟨gt,mt⟩
  have et : Env q z t.mem := mt.symm ▸ e
  have pt : Pool t.mem (z.start q) := mt.symm ▸ p
  have bt : Book q z s0 t.mem := mt.symm ▸ b
  have rt : armed q z true t := by unfold armed first outerRegs;rw [gt];exact r
  have t4 := (congrFun gt 4).trans h4
  by_cases cut : z.len<q.cut
  · rw [ite_eq_left cut] at tp ⊢
    refine (small_path h et pt tp t4 rt bt cut).mono ?_
    rintro u ⟨ug,u4,fu,rp,uv⟩
    rw [mt] at fu
    exact ⟨⟨u4,ug.1.2,fun _ => ug.2⟩,fu.mono (by simp [inside,changes,Args.start];intros;omega),
      b.pass l e (sub fu),v.pass e l fu,rp,uv⟩
  rw [ite_eq_right cut] at tp ⊢
  have zc : q.cut≤z.len := by omega
  rcases h with rfl|hw
  · refine (narrow_path et pt tp t4 rt bt zc).mono ?_
    rintro u ⟨u4,u15,_,f,rp,uv⟩
    rw [mt] at f
    refine ⟨⟨u4,u15,by simp [cut]⟩,f.mono ?_,⟨b.slots0.frame f ?_,
      (f.readLE _ _ ?_).trans b.root,(f.readLE _ _ ?_).trans b.want,(f.readLE _ _ ?_).trans b.dst,
      (f.readLE _ _ ?_).trans b.ra⟩,⟨(f.readLE _ _ ?_).trans v.cap,(f.readLE _ _ ?_).trans v.ptr,
      (f.readLE _ _ ?_).trans v.len,(bytes_frame f _ _ ?_).trans v.data⟩,rp,uv⟩ <;>
      simp [narrow,changes,c16,Config.save,Mgf.pushes,Args.start,Args.buf] <;> intros <;> omega
  · refine (wide_path hw et pt tp t4 rt bt zc).mono ?_
    rintro u ⟨ug,u4,fu,rp,uv⟩
    rw [mt] at fu
    exact ⟨⟨u4,ug.2,by simp [cut]⟩,fu.mono (by simp [inside,changes,Args.start];intros;omega),
      b.pass l e (sub fu),v.pass e l fu,rp,uv⟩


end Sha.Message
end HarnessX86.Process
