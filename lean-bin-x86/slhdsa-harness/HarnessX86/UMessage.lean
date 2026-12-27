import HarnessX86.UGather
import HarnessX86.UClose
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Sha.Thash
open Arena
open Janus.Arm64 (revBytesNat)
variable {m m0 m1 m2 : Memory} {s t u : State} {rs : List (Nat × Nat)}
  {sp d a k i n x y len off ptr ret origin : Nat} {bs xs ys : Bytes}
open Keys
variable {pk sk msg : Bytes} {p : Spec.Params} {ad : Spec.Adrs} {j b start last : Nat}
  {z : Args}
variable {w : Format}

def input (w : Format) (z : Args) (m : Memory) := text w (adrs m z.addr) (get w z m)
def running (w : Format) (pk msg : Bytes) :=
  if w.q.n=16 then
    (Digest.D32.serialize (Digest.D32.run (Seed.short pk w.q.n) msg (w.total/64))).take w.q.n
  else
    (Digest.D64.serialize (Digest.D64.run (Seed.long pk w.q.n) msg (w.total/128))).take w.q.n

theorem get_len (w : Format) (z : Args) (m : Memory) : (get w z m).length=w.data :=
  vals_len _ _ _ _ _

theorem full_len (h : Real w) (hm : msg.length=w.data) (ad : Spec.Adrs) :
    (text w ad msg).length=w.total := by
  rw [text,←tail h]
  have le (x n : Nat) : (leBytes x n).length=n := by simp [leBytes]
  simp only [List.length_append,Digest.comp_len,hm,List.length_replicate,le]
  have := (layout h).endEq
  omega

theorem running_spec (h : Real w) (hf : p.family=.sha2) (hn : p.n=w.q.n)
    (hp : pk.length=w.q.n) (hm : msg.length=w.data) (ad : Spec.Adrs) :
    running w pk (text w ad msg)=Spec.T p pk ad msg := by
  have hl := (layout h).width
  have ht := full_len h hm ad
  rw [Spec.T,hf]
  simp only [running,hn]
  by_cases b : w.q.n=16
  · have eq : Digest.D32.final (ad.compress++msg)=text w ad msg := by
      simp only [Digest.D32.final,List.length_append,Digest.comp_len,hm,text,trailer,ite_eq_left b]
    rw [ite_eq_left b,ite_eq_left b,List.append_assoc _ ad.compress msg,
      Digest.D32.seeded hp (by omega),eq,ht]
  · have eq : Digest.D64.final (ad.compress++msg)=text w ad msg := by
      simp only [Digest.D64.final,List.length_append,Digest.comp_len,hm,text,trailer,ite_eq_right b]
    rw [ite_eq_right b,ite_eq_right b,List.append_assoc _ ad.compress msg,
      Digest.D64.seeded hp (by omega),eq,ht]

theorem prepare (h : Real w) (e : Space w z s.mem) (pc : s.rip=BitVec.ofNat 64 w.q.thash)
    (h4 : s.regs 4=BitVec.ofNat 64 (z.sp+(w.frame-8))) (r : argRegs z s) :
    ReachesRet image (BitVec.ofNat 64 w.compress) s fun t =>
      Hold w z s t ∧ (w.q.n=16 → t.regs 1=0#64) ∧ MemFrame s.mem t.mem (w.writes z) ∧
      slots s t.mem (z.sp+w.localSz) w.push ∧
      outBytes t.mem (z.sp+w.buf) w.total=input w z s.mem := by
  have l := layout h
  have frame := l.sz
  have lo := e.lo
  have hs := e.hi
  have bs := e.away
  have fit := l.fit
  have endEq := l.endEq
  have bl := l.bufLo
  have loc : w.r=w.buf+22 := rfl
  refine chain (front h e pc h4 r) ?_
  rintro t tp ⟨⟨t4,rt,td⟩,rd,f,sl,addr,gap⟩
  have et := e.pass f (by simp [Format.writes];omega)
  refine chain ((packers h).1 s t z tp t4 rt rd (by omega) e.full (by omega)
    (et.wr (by omega) (by omega)) et.read) ?_
  rintro u up ⟨u4,ru,u1,g,d⟩
  have frameU : MemFrame s.mem u.mem (w.writes z) :=
    f.trans g (by simp [Format.writes];intros;omega)
  have eu := e.pass frameU (by simp [Format.writes];omega)
  refine ((packers h).2 u z.sp up u4 (by omega) (eu.wr (by omega) (by omega))).mono ?_
  rintro y ⟨regs,my⟩
  have d0 : outBytes u.mem (z.sp+w.r) w.data=get w z s.mem :=
    d.trans (vals_pass f (by simp [Format.writes];omega) l.width (by simpa using l.known.shape.cap))
  obtain ⟨p,o⟩ := pad_out h u.mem z.sp
    ((bytes_frame g _ _ (by simp;omega)).trans addr) d0
    ((bytes_frame g _ _ (by simp [Format.gapAt] <;> omega)).trans gap)
  rw [← my] at p o
  have wri : MemFrame t.mem y.mem [(z.sp+w.r,z.sp+w.localSz)] :=
    g.trans p (by simp;intros;omega)
  refine ⟨⟨by rw [regs,u4],?_,?_⟩,by rw [regs];exact u1,
    f.trans wri (by simp [Format.writes];intros;omega),sl.frame wri (by simp),o⟩
  · unfold Home;rw [regs];exact ru
  · intro c;rw [wri.readLE _ _ (by simp;omega)];exact td c

def effect (w : Format) (z : Args) :=
  [(z.sp-1400,z.sp+w.localSz),(z.dst,z.dst+w.q.n)]

def Compute (w : Format) :=
  ∀ (s t : State) (z : Args) (pk msg : Bytes), Space w z t.mem →
    t.rip=BitVec.ofNat 64 w.compress → Hold w z s t → (w.q.n=16 → t.regs 1=0#64) →
    Seed.Cached t.mem z.ctx w.q.n pk → outBytes t.mem (z.sp+w.buf) w.total=msg →
    ReachesRet image (BitVec.ofNat 64 w.leave) t fun u =>
      u.regs 4=BitVec.ofNat 64 z.sp ∧ Keep w s u ∧ MemFrame t.mem u.mem (effect w z) ∧
      outBytes u.mem z.dst w.q.n=running w pk msg

end Sha.Thash
end HarnessX86.Process
