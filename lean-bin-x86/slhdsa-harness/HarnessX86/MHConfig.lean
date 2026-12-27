import HarnessX86.MGProof
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 800000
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

structure Config where
  n : Nat
  frame : Nat
  ds : Nat
  rootAt : Nat
  mAt : Nat
  buf : Nat
  dig : Nat
  cut : Nat
  entry : Nat
  init : Nat
  next : Nat
  choose : Nat
  long : Nat
  short : Nat
  initS : Nat
  nextS : Nat
  third : Nat
  cp : Nat
  cpRet : Nat
  raw : Nat
  back : Nat
  grown : Nat
  done : Nat

def c16 : Config := ⟨16,464,104,72,24,112,376,16,
  0x2081c0,0x208225,0x2088ec,0x208265,0x20826f,0x2085f9,0x208633,0x208918,
  0x20894c,0x2086bd,0x2086d0,0x2086f0,0x208553,0x20871c,0x208584⟩
def c24 : Config := ⟨24,368,24,32,40,48,184,56,
  0x20e240,0x20e2a5,0x20e58c,0x20e2f5,0x20e2ff,0x20e41c,0x20e453,0x20e5b8,
  0x20e5e9,0x20e4ec,0x20e502,0x20e522,0x20e3aa,0x20e55c,0x20e3fc⟩
def c32 : Config := ⟨32,368,24,32,40,48,184,32,
  0x2148f0,0x214955,0x214c32,0x2149a8,0x2149b2,0x214abe,0x214af5,0x214c5e,
  0x214c8f,0x214b92,0x214ba8,0x214bc8,0x214a4c,0x214c02,0x214a9e⟩
def Real (q : Config) := q=c16 ∨ q=c24 ∨ q=c32
def Config.wide (q : Config) := decide (q.n≠16)
def Config.save (q : Config) := q.frame-56
def Config.hdr (q : Config) (sp : Nat) (inner : Bool) := if inner then sp+q.buf else sp
def Config.reqPC (q : Config) (inner : Bool) := if inner then q.initS else q.init
def Config.twoPC (q : Config) (inner : Bool) := if inner then q.nextS else q.next
def Config.outer (q : Config) := 2*q.n+width q.wide
def Config.inputBlock (q : Config) := 2*width q.wide

structure Layout (q : Config) : Prop where
  min : 16≤q.n
  high : q.n≤32
  frame : q.save+56=q.frame
  root : 24≤q.rootAt ∧ q.rootAt+8≤q.buf
  m : 24≤q.mAt ∧ q.mAt+8≤q.buf
  d : 24≤q.ds ∧ q.ds+8≤q.buf
  low : 48≤q.buf
  dig : q.buf+24≤q.dig ∧ q.dig+width q.wide≤q.save
  floor : q.frame≥368
  cut : q.cut+3*q.n=q.inputBlock
  outer : 64≤q.outer ∧ q.outer≤128
  width : 2*q.n≤width q.wide
  pad : 24≤q.mAt ∧ 0<q.cut ∧ q.cut≤56

variable {q : Config}
theorem Real.layout (h : Real q) : Layout q := by
  rcases h with rfl|rfl|rfl <;> constructor <;> decide

structure Args where
  sp : Nat
  origin : Nat
  d : Nat
  want : Nat
  a : Nat
  pub : Nat
  rt : Nat
  pm : Nat
  len : Nat
  r : Bytes
  pk : Bytes
  root : Bytes
  msg : Bytes

def Args.src (z : Args) := z.r++z.pk++z.root++z.msg
def Args.part (z : Args) := z.r++z.pk
def Args.inner (z : Args) (q : Config) := sha q.wide z.src
def Args.outer (z : Args) (q : Config) := z.part++z.inner q
def Args.hash (z : Args) (q : Config) := Spec.mgf1 (sha q.wide) (width q.wide) (z.outer q) z.want
def Args.buf (z : Args) (q : Config) := Arena.base+(z.origin+q.n)
def Args.start (z : Args) (q : Config) := z.origin+3*q.n

def initialRegs (z : Args) (s : State) :=
  s.regs 7=BitVec.ofNat 64 z.d ∧ s.regs 6=BitVec.ofNat 64 z.want ∧
  s.regs 2=BitVec.ofNat 64 z.a ∧ s.regs 1=BitVec.ofNat 64 z.pub ∧
  s.regs 8=BitVec.ofNat 64 z.rt ∧ s.regs 9=BitVec.ofNat 64 z.pm

def changes (q : Config) (z : Args) :=
  [(z.sp-1816,z.sp+q.frame-8),(Arena.base+z.origin,cursor+8)]
def localArea (q : Config) (z : Args) :=
  [(z.sp-1816,z.sp+24),(z.sp+q.buf,z.sp+q.save),(Arena.base+z.origin,cursor+8)]
def inside (q : Config) (z : Args) :=
  [(z.sp-1816,z.sp),(z.sp+q.buf,z.sp+q.save),(Arena.base+z.start q,cursor+8)]

structure Source (q : Config) (z : Args) (m : Memory) (a n : Nat) (xs : Bytes) : Prop where
  val : outBytes m a n=xs
  hi : a+n≤2^47
  apart : a+n≤Arena.base+z.origin ∨ z.sp+q.frame≤a
  read : m.accessible a n false

structure Env (q : Config) (z : Args) (m : Memory) : Prop where
  space : Scratch.Space z.sp (q.frame+8) m
  rand : Source q z m z.a q.n z.r
  pub : Source q z m z.pub q.n z.pk
  root : Source q z m z.rt q.n z.root
  msg : Source q z m z.pm z.len z.msg
  len : 1≤z.len ∧ z.len≤1048580
  dst : z.sp+q.frame≤z.d
  end0 : z.d+24≤2^47
  write : m.accessible z.d 24 true
  want : 8≤z.want ∧ z.want≤64
  room : z.origin+8192≤limit

variable {z : Args}

theorem Source.length (h : Source q z m a n xs) : xs.length=n := by rw [← h.val,out_len]

theorem Source.pass (h : Source q z m a n xs) (f : MemFrame m m1 (changes q z))
    (lo : bssEnd+1816≤z.sp) (ub : z.origin≤limit) (w : 368≤q.frame) :
    Source q z m1 a n xs := by
  obtain ⟨_,ce,_,le⟩ := Buffer.floor
  have ap := h.apart
  exact ⟨(bytes_frame f _ _ (by simp [changes];omega)).trans h.val,h.hi,h.apart,
    (f.accessible _ _ _).trans h.read⟩

theorem Env.pass (e : Env q z m) (l : Layout q) (f : MemFrame m m1 (changes q z)) :
    Env q z m1 := by
  have lo := e.space.low
  have ub : z.origin≤limit := by have := e.room;omega
  have bot := Buffer.floor.1
  have ce := Buffer.floor.2.1
  have eg := Buffer.floor.2.2.2
  exact ⟨e.space.pass f (by simp [changes];omega),e.rand.pass f lo ub l.floor,e.pub.pass f lo ub l.floor,
    e.root.pass f lo ub l.floor,e.msg.pass f lo ub l.floor,e.len,e.dst,e.end0,
    (f.accessible _ _ _).trans e.write,e.want,e.room⟩

theorem Env.localize (e : Env q z m) (l : Layout q) (f : MemFrame m m1 (localArea q z)) :
    Env q z m1 := by
  have := l.frame;have := l.low
  exact e.pass l (f.mono (by simp [changes,localArea];intros;omega))

theorem Env.next (e : Env q z m) (l : Layout q) (f : MemFrame m m1 (inside q z)) :
    Env q z m1 := by
  have := l.frame
  exact e.pass l (f.mono (by simp [changes,inside,Args.start];intros;omega))

theorem Env.top (e : Env q z m) : z.sp+q.frame+8≤2^47 := by have := e.space.high;omega

theorem Env.wr (e : Env q z m) (l : z.sp-1816≤a) (b : a+n≤z.sp+q.frame+8) :
    m.accessible a n true := e.space.wr l (by omega)

theorem Env.size (e : Env q z m) : z.src.length=3*q.n+z.len ∧ z.part.length=2*q.n ∧
    (z.outer q).length=q.outer := by
  simp only [Args.src,Args.part,Args.inner,Args.outer,Config.outer,List.length_append,
    Stream.length_sha,e.rand.length,e.pub.length,e.root.length,e.msg.length]
  omega


end Sha.Message
end HarnessX86.Process
