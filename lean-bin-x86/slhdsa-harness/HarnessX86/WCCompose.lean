import HarnessX86.WCSetup
import HarnessX86.WCAppend
import HarnessX86.WCFinish
namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic
open Janus (MemFrame Outside)
open Janus.Arm64.Memory
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

namespace Context
open Arena
variable {m m1 m2 : Memory} {s t u : State} {sp d ptr cap off n a len ret : Nat} {xs ys : Bytes}

open Part

theorem encoded (msg ctx : Bytes) : preBytes ctx.length ++ ctx ++ msg = Spec.withContext msg ctx := by
  simp [Spec.withContext,Spec.toByte,List.range_succ,preBytes]

theorem encoded_len (msg ctx : Bytes) : (Spec.withContext msg ctx).length = 2+ctx.length+msg.length := by
  rw [← encoded];simp [preBytes];omega

theorem extend {last next : Nat} (f : MemFrame m m1 (work sp off last))
    (g : MemFrame m1 m2 (region sp ptr next)) (a : Arena.base+off ≤ ptr) (b : last ≤ next) :
    MemFrame m m2 (work sp off next) :=
  f.trans g (by simp [work,region];intros;omega)

theorem compose (s t : State) (sp pm cp off : Nat) (msg ctx : Bytes)
    (tp : t.rip = 0x223ecd#64) (r : Setup s t sp pm cp ctx.length off)
    (lenm : s.regs 2 = BitVec.ofNat 64 msg.length)
    (ci : inputBase ≤ cp) (ch : cp+ctx.length ≤ bssEnd)
    (mi : inputBase ≤ pm) (mh : pm+msg.length ≤ bssEnd)
    (hc : outBytes s.mem cp ctx.length = ctx) (hm : outBytes s.mem pm msg.length = msg)
    (hn : ctx.length < 256) (budget : off+msg.length+2048 ≤ limit) :
    ReachesRet image 0x223f25 t fun u =>
      ∃ p c next, off+8 ≤ next ∧ next ≤ off+msg.length+2048 ∧ Arena.base+off ≤ p ∧ 0 < c ∧
      u.regs 4 = BitVec.ofNat 64 sp ∧ u.regs 3 = s.regs 7 ∧
      u.regs 5 = BitVec.ofNat 64 (Spec.withContext msg ctx).length ∧
      Pool u.mem next ∧ Vec u.mem sp p c next (Spec.withContext msg ctx) ∧
      slots s u.mem (sp+40) savedList ∧ MemFrame s.mem u.mem (work sp off next) := by
  have lo := r.area.lo
  have eq : Arena.base+limit = cursor := rfl
  have bot : cursor+8 = inputBase := rfl
  have mid : inputBase ≤ bssEnd := by decide
  have two : (preBytes ctx.length).length = 2 := rfl
  have csmall : cost 8 (preBytes ctx.length).length ctx.length ≤ 257 := by unfold cost;omega
  refine chain (Part.append .ctx t sp (off+8) (Arena.base+off) 8 cp (preBytes ctx.length) ctx
    r.area r.vec (by decide) tp r.stack r.ptr r.ctxLen ⟨two,r.cap⟩ (by omega) r.ctx
    ((bytes_frame r.frame _ _ (by simp [work];omega)).trans hc) ci ch) ?_
  rintro u up ⟨p,c,last,ol,lb,pl,cp0,cb,ku,nu,eu,vu,fu⟩
  have f := extend r.frame fu (Nat.le_refl _) ol
  have ln : (preBytes ctx.length ++ ctx).length ≤ 257 := by rw [List.length_append];omega
  have total : last+cost c (preBytes ctx.length ++ ctx).length msg.length ≤ off+msg.length+2048 := by
    unfold cost;omega
  have ust := r.saved.frame fu (by simp [savedList,region];omega)
  have um : u.mem.readLE (sp+32) 8 = pm :=
    (fu.readLE _ _ (by simp [region];omega)).trans r.msg
  refine (Part.append .msg u sp last p c pm (preBytes ctx.length ++ ctx) msg
    eu vu cp0 up (ku.1.trans r.stack) (nu.2 rfl).1 (ku.2.2.2.trans (r.msgLen.trans lenm))
    ⟨nu.1,(nu.2 rfl).2⟩ (by omega) um
    ((bytes_frame f _ _ (by simp [work];omega)).trans hm) mi mh).mono ?_
  rintro w ⟨p',c',next,onext,nb,ptr',pos,_,kw,nw,ew,vw,fw⟩
  rw [encoded] at vw nw
  exact ⟨p',c',next,by omega,by omega,by omega,pos,kw.1.trans (ku.1.trans r.stack),
    kw.2.1.trans (ku.2.1.trans r.dst),nw.1,ew.pool,vw,ust.frame fw (by simp [savedList,region];omega),
    extend f fw pl onext⟩

end Context
end HarnessX86.Process
