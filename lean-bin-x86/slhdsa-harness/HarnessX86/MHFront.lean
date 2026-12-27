import HarnessX86.MHSmallHash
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

def Args.front (z : Args) (q : Config) := z.triple++z.msg.take q.cut
def Args.suffix (z : Args) (q : Config) := z.msg.drop q.cut

theorem front_size (l : Layout q) (e : Env q z m) (h : q.cut≤z.len) :
    (z.front q).length=q.inputBlock := by
  rw [Args.front,List.length_append,tripleLength e,List.length_take,e.msg.length,Nat.min_eq_left h]
  have := l.cut
  omega

theorem exactSplit (z : Args) (q : Config) : z.front q++z.suffix q=z.src := by
  rw [Args.front,Args.suffix,List.append_assoc,List.take_append_drop];rfl

theorem hashed32 (h : xs.length=64) (ys : Bytes) :
    Stream.S32.hash (Spec.SHA256.compress Spec.SHA256.H0 xs) 64 ys=Spec.sha256 (xs++ys) := by
  open Digest.D32 Spec.SHA256 in
    change _=serialize (run H0 (Spec.SHA256.pad (xs++ys)) ((Spec.SHA256.pad (xs++ys)).length/64))
    rw [pad_eq h,List.length_append,h,
      show (64+(final ys).length)/64=(final ys).length/64+1 by omega,advance h]
    rfl

theorem hashed64 (h : xs.length=128) (ys : Bytes) :
    Stream.S64.hash (Spec.SHA512.compress Spec.SHA512.H0 xs) 128 ys=Spec.sha512 (xs++ys) := by
  open Digest.D64 Spec.SHA512 in
    change _=serialize (run H0 (Spec.SHA512.pad (xs++ys)) ((Spec.SHA512.pad (xs++ys)).length/128))
    rw [pad_eq h,List.length_append,h,
      show (128+(final ys).length)/128=(final ys).length/128+1 by omega,advance h]
    rfl


theorem Source.slice (r : Source q z m z.pm z.len z.msg) (h : q.cut≤z.len) :
    outBytes m z.pm q.cut=z.msg.take q.cut ∧ outBytes m (z.pm+q.cut) (z.len-q.cut)=z.suffix q :=
  ⟨by rw [out_take _ _ _ _ h,r.val],by rw [out_drop _ _ _ _ h,r.val];rfl⟩

theorem continueSpace (l : Layout q) (e : Env q z m) (p : Pool m (z.start q)) (h : q.cut≤z.len) :
    Stream.Window z.sp (z.start q) (z.sp+q.dig) (z.pm+q.cut) (z.len-q.cut) (width q.wide) m := by
  have lo := e.space.low
  have hi := e.top
  have fr := l.frame
  have dig := l.dig
  have ap := e.msg.apart
  have ht := e.msg.hi
  have rb := e.room
  have sz := l.high
  obtain ⟨bot,ce,ct,edge⟩ := Buffer.floor
  refine ⟨lo,by omega,e.space.align,e.wr (by omega) (by omega),e.wr (by omega) (by omega),
    by omega,by omega,accessible_mono _ e.msg.read (by omega) (by omega),by omega,by omega,
    ?_,?_,p,e.space.rom⟩ <;> unfold Args.start <;> omega


end Sha.Message
end HarnessX86.Process
