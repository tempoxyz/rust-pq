import Harness.Sha2.Chain32Pro
open Arm64 ProofLib Harness.MemOps
namespace Harness.Sha2.Chain32
open Harness.Sha2.Sched Harness.Sha2.SF256
arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem view (a : BitVec 64) :
    memRegion a 800 =
      memRegion a 16 ∗
       memRegion (a + 16#64) 8 ∗
       memRegion (a + 24#64) 8 ∗
       memRegion (a + 32#64) 8 ∗
       memRegion (a + 40#64) 8 ∗
       memRegion (a + 48#64) 8 ∗
       memRegion (a + 56#64) 8 ∗
       memRegion (a + 64#64) 4 ∗
       memRegion (a + 68#64) 4 ∗
       memRegion (a + 72#64) 4 ∗
       memRegion (a + 76#64) 4 ∗
       memRegion (a + 80#64) 4 ∗
       memRegion (a + 84#64) 4 ∗
       memRegion (a + 88#64) 4 ∗
       memRegion (a + 92#64) 4 ∗
       memRegion (a + 96#64) 4 ∗
       memRegion (a + 100#64) 4 ∗
       memRegion (a + 104#64) 4 ∗
       memRegion (a + 108#64) 4 ∗
       memRegion (a + 112#64) 8 ∗
       memRegion (a + 120#64) 8 ∗
       memRegion (a + 128#64) 12 ∗
       memRegion (a + 140#64) 4 ∗
       memRegion (a + 144#64) 4 ∗
       memRegion (a + 148#64) 4 ∗
       memRegion (a + 152#64) 4 ∗
       memRegion (a + 156#64) 4 ∗
       memRegion (a + 160#64) 8 ∗
       memRegion (a + 168#64) 8 ∗
       memRegion (a + 176#64) 256 ∗
       memRegion (a + 432#64) 256 ∗
       memRegion (a + 688#64) 8 ∗
       memRegion (a + 696#64) 4 ∗
       memRegion (a + 700#64) 4 ∗
       memRegion (a + 704#64) 8 ∗
       memRegion (a + 712#64) 8 ∗
       memRegion (a + 720#64) 8 ∗
       memRegion (a + 728#64) 8 ∗
       memRegion (a + 736#64) 8 ∗
       memRegion (a + 744#64) 8 ∗
       memRegion (a + 752#64) 8 ∗
       memRegion (a + 760#64) 8 ∗
       memRegion (a + 768#64) 8 ∗
       memRegion (a + 776#64) 8 ∗
       memRegion (a + 784#64) 8 ∗
       memRegion (a + 792#64) 8 := by
  rw [memRegion_split' (b := a) (N := 800) (n := 16) (k := 784) (b' := a + 16#64) rfl rfl (by decide),
    memRegion_split' (b := a + 16#64) (N := 784) (n := 8) (k := 776) (b' := a + 24#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 24#64) (N := 776) (n := 8) (k := 768) (b' := a + 32#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 32#64) (N := 768) (n := 8) (k := 760) (b' := a + 40#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 40#64) (N := 760) (n := 8) (k := 752) (b' := a + 48#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 48#64) (N := 752) (n := 8) (k := 744) (b' := a + 56#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 56#64) (N := 744) (n := 8) (k := 736) (b' := a + 64#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 64#64) (N := 736) (n := 4) (k := 732) (b' := a + 68#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 68#64) (N := 732) (n := 4) (k := 728) (b' := a + 72#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 72#64) (N := 728) (n := 4) (k := 724) (b' := a + 76#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 76#64) (N := 724) (n := 4) (k := 720) (b' := a + 80#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 80#64) (N := 720) (n := 4) (k := 716) (b' := a + 84#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 84#64) (N := 716) (n := 4) (k := 712) (b' := a + 88#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 88#64) (N := 712) (n := 4) (k := 708) (b' := a + 92#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 92#64) (N := 708) (n := 4) (k := 704) (b' := a + 96#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 96#64) (N := 704) (n := 4) (k := 700) (b' := a + 100#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 100#64) (N := 700) (n := 4) (k := 696) (b' := a + 104#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 104#64) (N := 696) (n := 4) (k := 692) (b' := a + 108#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 108#64) (N := 692) (n := 4) (k := 688) (b' := a + 112#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 112#64) (N := 688) (n := 8) (k := 680) (b' := a + 120#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 120#64) (N := 680) (n := 8) (k := 672) (b' := a + 128#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 128#64) (N := 672) (n := 12) (k := 660) (b' := a + 140#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 140#64) (N := 660) (n := 4) (k := 656) (b' := a + 144#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 144#64) (N := 656) (n := 4) (k := 652) (b' := a + 148#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 148#64) (N := 652) (n := 4) (k := 648) (b' := a + 152#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 152#64) (N := 648) (n := 4) (k := 644) (b' := a + 156#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 156#64) (N := 644) (n := 4) (k := 640) (b' := a + 160#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 160#64) (N := 640) (n := 8) (k := 632) (b' := a + 168#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 168#64) (N := 632) (n := 8) (k := 624) (b' := a + 176#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 176#64) (N := 624) (n := 256) (k := 368) (b' := a + 432#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 432#64) (N := 368) (n := 256) (k := 112) (b' := a + 688#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 688#64) (N := 112) (n := 8) (k := 104) (b' := a + 696#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 696#64) (N := 104) (n := 4) (k := 100) (b' := a + 700#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 700#64) (N := 100) (n := 4) (k := 96) (b' := a + 704#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 704#64) (N := 96) (n := 8) (k := 88) (b' := a + 712#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 712#64) (N := 88) (n := 8) (k := 80) (b' := a + 720#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 720#64) (N := 80) (n := 8) (k := 72) (b' := a + 728#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 728#64) (N := 72) (n := 8) (k := 64) (b' := a + 736#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 736#64) (N := 64) (n := 8) (k := 56) (b' := a + 744#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 744#64) (N := 56) (n := 8) (k := 48) (b' := a + 752#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 752#64) (N := 48) (n := 8) (k := 40) (b' := a + 760#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 760#64) (N := 40) (n := 8) (k := 32) (b' := a + 768#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 768#64) (N := 32) (n := 8) (k := 24) (b' := a + 776#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 776#64) (N := 24) (n := 8) (k := 16) (b' := a + 784#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide),
    memRegion_split' (b := a + 784#64) (N := 16) (n := 8) (k := 8) (b' := a + 792#64) rfl (by rw [BitVec.add_assoc]; rfl) (by decide)]

set_option maxHeartbeats 16000000 in
theorem closeFrame (sp : BitVec 64) (u16 u24 u32 u40 u48 u56 u112 u120 u160 u168 u688 u704 u712 u720 u728 u736 u744 u752 u760 u768 u776 u784 u792 : BitVec 64)
    (u64 u68 u72 u76 u80 u84 u88 u92 u96 u100 u104 u108 u140 u144 u148 u152 u156 u696 u700 : BitVec 32) :
    (memRegion (sp - 800#64) 16 ∗
       (((sp - 800#64) + 16#64) ↦₆₄ u16) ∗
       (((sp - 800#64) + 24#64) ↦₆₄ u24) ∗
       (((sp - 800#64) + 32#64) ↦₆₄ u32) ∗
       (((sp - 800#64) + 40#64) ↦₆₄ u40) ∗
       (((sp - 800#64) + 48#64) ↦₆₄ u48) ∗
       (((sp - 800#64) + 56#64) ↦₆₄ u56) ∗
       (((sp - 800#64) + 64#64) ↦₃₂ u64) ∗
       (((sp - 800#64) + 68#64) ↦₃₂ u68) ∗
       (((sp - 800#64) + 72#64) ↦₃₂ u72) ∗
       (((sp - 800#64) + 76#64) ↦₃₂ u76) ∗
       (((sp - 800#64) + 80#64) ↦₃₂ u80) ∗
       (((sp - 800#64) + 84#64) ↦₃₂ u84) ∗
       (((sp - 800#64) + 88#64) ↦₃₂ u88) ∗
       (((sp - 800#64) + 92#64) ↦₃₂ u92) ∗
       (((sp - 800#64) + 96#64) ↦₃₂ u96) ∗
       (((sp - 800#64) + 100#64) ↦₃₂ u100) ∗
       (((sp - 800#64) + 104#64) ↦₃₂ u104) ∗
       (((sp - 800#64) + 108#64) ↦₃₂ u108) ∗
       (((sp - 800#64) + 112#64) ↦₆₄ u112) ∗
       (((sp - 800#64) + 120#64) ↦₆₄ u120) ∗
       memRegion ((sp - 800#64) + 128#64) 12 ∗
       (((sp - 800#64) + 140#64) ↦₃₂ u140) ∗
       (((sp - 800#64) + 144#64) ↦₃₂ u144) ∗
       (((sp - 800#64) + 148#64) ↦₃₂ u148) ∗
       (((sp - 800#64) + 152#64) ↦₃₂ u152) ∗
       (((sp - 800#64) + 156#64) ↦₃₂ u156) ∗
       (((sp - 800#64) + 160#64) ↦₆₄ u160) ∗
       (((sp - 800#64) + 168#64) ↦₆₄ u168) ∗
       memRegion ((sp - 800#64) + 176#64) 256 ∗
       memRegion ((sp - 800#64) + 432#64) 256 ∗
       (((sp - 800#64) + 688#64) ↦₆₄ u688) ∗
       (((sp - 800#64) + 696#64) ↦₃₂ u696) ∗
       (((sp - 800#64) + 700#64) ↦₃₂ u700) ∗
       (((sp - 800#64) + 704#64) ↦₆₄ u704) ∗
       (((sp - 800#64) + 712#64) ↦₆₄ u712) ∗
       (((sp - 800#64) + 720#64) ↦₆₄ u720) ∗
       (((sp - 800#64) + 728#64) ↦₆₄ u728) ∗
       (((sp - 800#64) + 736#64) ↦₆₄ u736) ∗
       (((sp - 800#64) + 744#64) ↦₆₄ u744) ∗
       (((sp - 800#64) + 752#64) ↦₆₄ u752) ∗
       (((sp - 800#64) + 760#64) ↦₆₄ u760) ∗
       (((sp - 800#64) + 768#64) ↦₆₄ u768) ∗
       (((sp - 800#64) + 776#64) ↦₆₄ u776) ∗
       (((sp - 800#64) + 784#64) ↦₆₄ u784) ∗
       (((sp - 800#64) + 792#64) ↦₆₄ u792)) ⊢ stackFrameAt sp 800 := by
  rw [stackFrameAt_eq_memRegion _ _ (by decide),view]
  exact (sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono_right (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo32_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
    (pointsTo64_entails_memRegion _ _))))))))))))))))))))))))))))))))))))))))))))))

end Harness.Sha2.Chain32
