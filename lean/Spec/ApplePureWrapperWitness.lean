import Spec.ArmPureWrapper
import Spec.AppleVerifyBodyWitness
import Spec.AppleInternalSignerWitness
namespace LinkedApplePure
open Spec.ArmPureWrapper
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def frameWords : Array Nat := #[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xaa0303f6,0xaa0203f7,
 0xaa0103f4,0xaa0003f5,0xaa0803f3,0x52800028,0xa900a3ff,0xf9000fff,0x910023e0,0x94018412,
 0xf9400be8,0x3900011f,0x52800028,0xf9000fe8,0xf94007e8,0xf100051f,0x54000061,0x910023e0,
 0x94018409,0xf9400be8,0x39000516,0x52800048,0xf9000fe8,0xf94007e9,0xd1000928,0xeb0802df,
 0x54000408,0x52800048,0xb4000116,0xf9400be9,0x8b080120,0xaa1703e1,0xaa1603e2,0x940186a2,
 0xf9400fe8,0xf94007e9,0x8b160101,0xcb010128,0xf9000fe1,0xeb08029f,0x54000348,0xb40000f4,
 0xf9400be8,0x8b010100,0xaa1503e1,0xaa1403e2,0x94018695,0xf9400fe1,0x8b140028,0x3cc083e0,
 0x3d800260,0xf9000a68,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e0,0x52800041,0xaa1603e2,0x52800023,0x52800024,0x94016d6f,0xf9400fe8,0x17ffffdc,
 0x910023e0,0xaa1403e2,0x52800023,0x52800024,0x94016d68,0xf9400fe1,0x17ffffe2,0xaa0003f3,
 0xf94007e1,0xb4000081,0xf9400be0,0x52800022,0x97fdb7ff,0xaa1303e0,0x940185f5]
def shake_128s_verify : Image := ⟨.verify,Spec.shake_128s.n,LinkedAppleVerifyBody.shake_128s_image.gate.param,LinkedAppleVerifyBody.shake_128s_image.gate.params,Spec.shake_128s.sigBytes,0x1000c63f4,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x900002e0,0x91098000,0x97ffb1e4,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2bbc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x14000493,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011f8,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000bc7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdca3d,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdca35,0xaa1403e0,0x9401982b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_128s_image.body,0x1000b3e88,0x1000255a4⟩
theorem shake_128s_verify_paths : ∀ c s e, run shake_128s_verify c s e = some (route shake_128s_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_128s_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_128s_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_128s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_128s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_128s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_128s msg sig ctx pk :=
  verify_eq shake_128s_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_128s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_128s m sig pk) f.payload_eq)) direct
def shake_128s_slh_verify : Image := ⟨.verify,Spec.shake_128s.n,LinkedAppleVerifyBody.shake_128s_image.gate.param,LinkedAppleVerifyBody.shake_128s_image.gate.params,Spec.shake_128s.sigBytes,0x1000c6260,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x900002e0,0x91098000,0x97ffb249,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2bbc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x14000493,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011f8,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000bc7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdca3d,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdca35,0xaa1403e0,0x9401982b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_128s_image.body,0x1000b3e88,0x1000255a4⟩
theorem shake_128s_slh_verify_paths : ∀ c s e, run shake_128s_slh_verify c s e = some (route shake_128s_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_128s_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_128s_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_128s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_128s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_128s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_128s msg sig ctx pk :=
  verify_eq shake_128s_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_128s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_128s m sig pk) f.payload_eq)) direct
def shake_128s_sign : Image := ⟨.sign,Spec.shake_128s.n,LinkedInternalSigner.shake_128s.cfg.param,LinkedInternalSigner.shake_128s.cfg.params,Spec.shake_128s.sigBytes,0x1000c63a8,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x900002e0,0x91098000,
 0x52800806,0x17ffc066],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128s.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128s_sign_paths : ∀ c s e, run shake_128s_sign c s e = some (route shake_128s_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128s_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128s_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128s msg ctx key rand :=
  sign_eq shake_128s_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128s m key rand) f.payload_eq)) direct
def shake_128s_slh_sign : Image := ⟨.sign,Spec.shake_128s.n,LinkedInternalSigner.shake_128s.cfg.param,LinkedInternalSigner.shake_128s.cfg.params,Spec.shake_128s.sigBytes,0x1000c643c,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x900002e0,0x91098000,
 0x52800806,0x17ffc041],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128s.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128s_slh_sign_paths : ∀ c s e, run shake_128s_slh_sign c s e = some (route shake_128s_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128s_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128s_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128s msg ctx key rand :=
  sign_eq shake_128s_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128s m key rand) f.payload_eq)) direct
def shake_128s_sign_deterministic : Image := ⟨.deterministic,Spec.shake_128s.n,LinkedInternalSigner.shake_128s.cfg.param,LinkedInternalSigner.shake_128s.cfg.params,Spec.shake_128s.sigBytes,0x1000c62c8,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0x3dc008a0,0x3d8003e0,0x900002e0,0x91098000,0x910003e7,0x52800806,0x97ffc099,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128s.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128s_sign_deterministic_paths : ∀ c s e, run shake_128s_sign_deterministic c s e = some (route shake_128s_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128s_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128s_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128s f.payload key (Spec.block Spec.shake_128s key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128s (Spec.withContext msg ctx) key (Spec.block Spec.shake_128s key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128s msg ctx key (Spec.block Spec.shake_128s key 2) :=
  sign_eq shake_128s_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128s m key (Spec.block Spec.shake_128s key 2)) f.payload_eq)) direct
def shake_128f_verify : Image := ⟨.verify,Spec.shake_128f.n,LinkedAppleVerifyBody.shake_128f_image.gate.param,LinkedAppleVerifyBody.shake_128f_image.gate.params,Spec.shake_128f.sigBytes,0x1000c7aac,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0xf00002c0,0x910ac000,0x97ffac36,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2bbc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x14000493,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011f8,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000bc7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdca3d,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdca35,0xaa1403e0,0x9401982b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_128f_image.body,0x1000b3e88,0x1000255a4⟩
theorem shake_128f_verify_paths : ∀ c s e, run shake_128f_verify c s e = some (route shake_128f_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_128f_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_128f_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_128f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_128f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_128f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_128f msg sig ctx pk :=
  verify_eq shake_128f_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_128f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_128f m sig pk) f.payload_eq)) direct
def shake_128f_slh_verify : Image := ⟨.verify,Spec.shake_128f.n,LinkedAppleVerifyBody.shake_128f_image.gate.param,LinkedAppleVerifyBody.shake_128f_image.gate.params,Spec.shake_128f.sigBytes,0x1000c7918,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0xf00002c0,0x910ac000,0x97ffac9b,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2bbc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x14000493,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011f8,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000bc7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdca3d,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdca35,0xaa1403e0,0x9401982b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_128f_image.body,0x1000b3e88,0x1000255a4⟩
theorem shake_128f_slh_verify_paths : ∀ c s e, run shake_128f_slh_verify c s e = some (route shake_128f_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_128f_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_128f_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_128f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_128f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_128f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_128f msg sig ctx pk :=
  verify_eq shake_128f_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_128f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_128f m sig pk) f.payload_eq)) direct
def shake_128f_sign : Image := ⟨.sign,Spec.shake_128f.n,LinkedInternalSigner.shake_128f.cfg.param,LinkedInternalSigner.shake_128f.cfg.params,Spec.shake_128f.sigBytes,0x1000c7a60,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910ac000,
 0x52800806,0x17ffbab8],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128f.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128f_sign_paths : ∀ c s e, run shake_128f_sign c s e = some (route shake_128f_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128f_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128f_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128f msg ctx key rand :=
  sign_eq shake_128f_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128f m key rand) f.payload_eq)) direct
def shake_128f_slh_sign : Image := ⟨.sign,Spec.shake_128f.n,LinkedInternalSigner.shake_128f.cfg.param,LinkedInternalSigner.shake_128f.cfg.params,Spec.shake_128f.sigBytes,0x1000c7af4,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910ac000,
 0x52800806,0x17ffba93],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128f.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128f_slh_sign_paths : ∀ c s e, run shake_128f_slh_sign c s e = some (route shake_128f_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128f_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128f_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128f msg ctx key rand :=
  sign_eq shake_128f_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128f m key rand) f.payload_eq)) direct
def shake_128f_sign_deterministic : Image := ⟨.deterministic,Spec.shake_128f.n,LinkedInternalSigner.shake_128f.cfg.param,LinkedInternalSigner.shake_128f.cfg.params,Spec.shake_128f.sigBytes,0x1000c7980,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0x3dc008a0,0x3d8003e0,0xf00002c0,0x910ac000,0x910003e7,0x52800806,0x97ffbaeb,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b6564,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff258,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x9400039c,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff88f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbbde,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbbd7,0xaa1403e0,0x940189cd],0x1000b7458,frameWords,LinkedInternalSigner.shake_128f.body,0x1000b2f1c,0x1000255a4⟩
theorem shake_128f_sign_deterministic_paths : ∀ c s e, run shake_128f_sign_deterministic c s e = some (route shake_128f_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_128f_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_128f_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_128f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_128f f.payload key (Spec.block Spec.shake_128f key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_128f (Spec.withContext msg ctx) key (Spec.block Spec.shake_128f key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_128f msg ctx key (Spec.block Spec.shake_128f key 2) :=
  sign_eq shake_128f_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_128f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_128f m key (Spec.block Spec.shake_128f key 2)) f.payload_eq)) direct
def shake_192s_verify : Image := ⟨.verify,Spec.shake_192s.n,LinkedAppleVerifyBody.shake_192s_image.gate.param,LinkedAppleVerifyBody.shake_192s_image.gate.params,Spec.shake_192s.sigBytes,0x1000bee20,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xf0000300,0x91368000,0x97ffcfa1,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2cdc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x1400053e,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011b0,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000c71,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9f5,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9ed,0xaa1403e0,0x940197e3],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_192s_image.body,0x1000b4254,0x1000255a4⟩
theorem shake_192s_verify_paths : ∀ c s e, run shake_192s_verify c s e = some (route shake_192s_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_192s_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_192s_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_192s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_192s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_192s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_192s msg sig ctx pk :=
  verify_eq shake_192s_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_192s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_192s m sig pk) f.payload_eq)) direct
def shake_192s_slh_verify : Image := ⟨.verify,Spec.shake_192s.n,LinkedAppleVerifyBody.shake_192s_image.gate.param,LinkedAppleVerifyBody.shake_192s_image.gate.params,Spec.shake_192s.sigBytes,0x1000bec6c,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xf0000300,0x91368000,0x97ffd00e,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2cdc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x1400053e,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011b0,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000c71,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9f5,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9ed,0xaa1403e0,0x940197e3],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_192s_image.body,0x1000b4254,0x1000255a4⟩
theorem shake_192s_slh_verify_paths : ∀ c s e, run shake_192s_slh_verify c s e = some (route shake_192s_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_192s_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_192s_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_192s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_192s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_192s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_192s msg sig ctx pk :=
  verify_eq shake_192s_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_192s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_192s m sig pk) f.payload_eq)) direct
def shake_192s_sign : Image := ⟨.sign,Spec.shake_192s.n,LinkedInternalSigner.shake_192s.cfg.param,LinkedInternalSigner.shake_192s.cfg.params,Spec.shake_192s.sigBytes,0x1000bedd4,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf0000300,0x91368000,
 0x52800c06,0x17ffde17],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192s.body,0x1000b3430,0x1000255a4⟩
theorem shake_192s_sign_paths : ∀ c s e, run shake_192s_sign c s e = some (route shake_192s_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192s_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192s_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192s msg ctx key rand :=
  sign_eq shake_192s_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192s m key rand) f.payload_eq)) direct
def shake_192s_slh_sign : Image := ⟨.sign,Spec.shake_192s.n,LinkedInternalSigner.shake_192s.cfg.param,LinkedInternalSigner.shake_192s.cfg.params,Spec.shake_192s.sigBytes,0x1000bee68,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf0000300,0x91368000,
 0x52800c06,0x17ffddf2],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192s.body,0x1000b3430,0x1000255a4⟩
theorem shake_192s_slh_sign_paths : ∀ c s e, run shake_192s_slh_sign c s e = some (route shake_192s_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192s_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192s_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192s msg ctx key rand :=
  sign_eq shake_192s_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192s m key rand) f.payload_eq)) direct
def shake_192s_sign_deterministic : Image := ⟨.deterministic,Spec.shake_192s.n,LinkedInternalSigner.shake_192s.cfg.param,LinkedInternalSigner.shake_192s.cfg.params,Spec.shake_192s.sigBytes,0x1000becd4,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0x3dc00ca0,0x3d8003e0,0xf94020a9,0xf9000be9,0xf0000300,0x91368000,0x910003e7,0x52800c06,
 0x97ffde50,0xa9427bfd,0x9100c3ff,0xd65f03c0],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192s.body,0x1000b3430,0x1000255a4⟩
theorem shake_192s_sign_deterministic_paths : ∀ c s e, run shake_192s_sign_deterministic c s e = some (route shake_192s_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192s_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192s_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192s f.payload key (Spec.block Spec.shake_192s key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192s (Spec.withContext msg ctx) key (Spec.block Spec.shake_192s key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192s msg ctx key (Spec.block Spec.shake_192s key 2) :=
  sign_eq shake_192s_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192s m key (Spec.block Spec.shake_192s key 2)) f.payload_eq)) direct
def shake_192f_verify : Image := ⟨.verify,Spec.shake_192f.n,LinkedAppleVerifyBody.shake_192f_image.gate.param,LinkedAppleVerifyBody.shake_192f_image.gate.params,Spec.shake_192f.sigBytes,0x1000c0f94,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xb0000300,0x9138c000,0x97ffc744,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2cdc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x1400053e,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011b0,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000c71,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9f5,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9ed,0xaa1403e0,0x940197e3],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_192f_image.body,0x1000b4254,0x1000255a4⟩
theorem shake_192f_verify_paths : ∀ c s e, run shake_192f_verify c s e = some (route shake_192f_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_192f_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_192f_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_192f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_192f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_192f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_192f msg sig ctx pk :=
  verify_eq shake_192f_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_192f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_192f m sig pk) f.payload_eq)) direct
def shake_192f_slh_verify : Image := ⟨.verify,Spec.shake_192f.n,LinkedAppleVerifyBody.shake_192f_image.gate.param,LinkedAppleVerifyBody.shake_192f_image.gate.params,Spec.shake_192f.sigBytes,0x1000c0de0,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xb0000300,0x9138c000,0x97ffc7b1,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2cdc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x1400053e,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x940011b0,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000c71,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9f5,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9ed,0xaa1403e0,0x940197e3],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_192f_image.body,0x1000b4254,0x1000255a4⟩
theorem shake_192f_slh_verify_paths : ∀ c s e, run shake_192f_slh_verify c s e = some (route shake_192f_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_192f_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_192f_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_192f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_192f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_192f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_192f msg sig ctx pk :=
  verify_eq shake_192f_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_192f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_192f m sig pk) f.payload_eq)) direct
def shake_192f_sign : Image := ⟨.sign,Spec.shake_192f.n,LinkedInternalSigner.shake_192f.cfg.param,LinkedInternalSigner.shake_192f.cfg.params,Spec.shake_192f.sigBytes,0x1000c0f48,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xb0000300,0x9138c000,
 0x52800c06,0x17ffd5ba],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192f.body,0x1000b3430,0x1000255a4⟩
theorem shake_192f_sign_paths : ∀ c s e, run shake_192f_sign c s e = some (route shake_192f_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192f_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192f_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192f msg ctx key rand :=
  sign_eq shake_192f_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192f m key rand) f.payload_eq)) direct
def shake_192f_slh_sign : Image := ⟨.sign,Spec.shake_192f.n,LinkedInternalSigner.shake_192f.cfg.param,LinkedInternalSigner.shake_192f.cfg.params,Spec.shake_192f.sigBytes,0x1000c0fdc,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xb0000300,0x9138c000,
 0x52800c06,0x17ffd595],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192f.body,0x1000b3430,0x1000255a4⟩
theorem shake_192f_slh_sign_paths : ∀ c s e, run shake_192f_slh_sign c s e = some (route shake_192f_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192f_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192f_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192f msg ctx key rand :=
  sign_eq shake_192f_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192f m key rand) f.payload_eq)) direct
def shake_192f_sign_deterministic : Image := ⟨.deterministic,Spec.shake_192f.n,LinkedInternalSigner.shake_192f.cfg.param,LinkedInternalSigner.shake_192f.cfg.params,Spec.shake_192f.sigBytes,0x1000c0e48,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0x3dc00ca0,0x3d8003e0,0xf94020a9,0xf9000be9,0xb0000300,0x9138c000,0x910003e7,0x52800c06,
 0x97ffd5f3,0xa9427bfd,0x9100c3ff,0xd65f03c0],0x1000b6654,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff361,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000360,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fff98a,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbba2,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb9b,0xaa1403e0,0x94018991],0x1000b7458,frameWords,LinkedInternalSigner.shake_192f.body,0x1000b3430,0x1000255a4⟩
theorem shake_192f_sign_deterministic_paths : ∀ c s e, run shake_192f_sign_deterministic c s e = some (route shake_192f_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_192f_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_192f_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_192f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_192f f.payload key (Spec.block Spec.shake_192f key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_192f (Spec.withContext msg ctx) key (Spec.block Spec.shake_192f key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_192f msg ctx key (Spec.block Spec.shake_192f key 2) :=
  sign_eq shake_192f_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_192f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_192f m key (Spec.block Spec.shake_192f key 2)) f.payload_eq)) direct
def shake_256s_verify : Image := ⟨.verify,Spec.shake_256s.n,LinkedAppleVerifyBody.shake_256s_image.gate.param,LinkedAppleVerifyBody.shake_256s_image.gate.params,Spec.shake_256s.sigBytes,0x1000c7cd4,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xf00002c0,0x910b6000,0x97ffac3c,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2dfc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x140005b5,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x94001168,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000ce7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9ad,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9a5,0xaa1403e0,0x9401979b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_256s_image.body,0x1000b4550,0x1000255a4⟩
theorem shake_256s_verify_paths : ∀ c s e, run shake_256s_verify c s e = some (route shake_256s_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_256s_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_256s_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_256s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_256s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_256s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_256s msg sig ctx pk :=
  verify_eq shake_256s_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_256s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_256s m sig pk) f.payload_eq)) direct
def shake_256s_slh_verify : Image := ⟨.verify,Spec.shake_256s.n,LinkedAppleVerifyBody.shake_256s_image.gate.param,LinkedAppleVerifyBody.shake_256s_image.gate.params,Spec.shake_256s.sigBytes,0x1000c7b1c,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xf00002c0,0x910b6000,0x97ffacaa,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2dfc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x140005b5,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x94001168,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000ce7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9ad,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9a5,0xaa1403e0,0x9401979b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_256s_image.body,0x1000b4550,0x1000255a4⟩
theorem shake_256s_slh_verify_paths : ∀ c s e, run shake_256s_slh_verify c s e = some (route shake_256s_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_256s_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_256s_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_256s_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_256s f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_256s (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_256s msg sig ctx pk :=
  verify_eq shake_256s_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_256s_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_256s m sig pk) f.payload_eq)) direct
def shake_256s_sign : Image := ⟨.sign,Spec.shake_256s.n,LinkedInternalSigner.shake_256s.cfg.param,LinkedInternalSigner.shake_256s.cfg.params,Spec.shake_256s.sigBytes,0x1000c7c88,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910b6000,
 0x52801006,0x17ffbaa6],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256s.body,0x1000b396c,0x1000255a4⟩
theorem shake_256s_sign_paths : ∀ c s e, run shake_256s_sign c s e = some (route shake_256s_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256s_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256s_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256s msg ctx key rand :=
  sign_eq shake_256s_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256s m key rand) f.payload_eq)) direct
def shake_256s_slh_sign : Image := ⟨.sign,Spec.shake_256s.n,LinkedInternalSigner.shake_256s.cfg.param,LinkedInternalSigner.shake_256s.cfg.params,Spec.shake_256s.sigBytes,0x1000c7d1c,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910b6000,
 0x52801006,0x17ffba81],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256s.body,0x1000b396c,0x1000255a4⟩
theorem shake_256s_slh_sign_paths : ∀ c s e, run shake_256s_slh_sign c s e = some (route shake_256s_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256s_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256s_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256s f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256s (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256s msg ctx key rand :=
  sign_eq shake_256s_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256s m key rand) f.payload_eq)) direct
def shake_256s_sign_deterministic : Image := ⟨.deterministic,Spec.shake_256s.n,LinkedInternalSigner.shake_256s.cfg.param,LinkedInternalSigner.shake_256s.cfg.params,Spec.shake_256s.sigBytes,0x1000c7b84,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0xad4204a0,0xad0007e0,0xf00002c0,0x910b6000,0x910003e7,0x52801006,0x97ffbae2,0xa9427bfd,
 0x9100c3ff,0xd65f03c0],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256s.body,0x1000b396c,0x1000255a4⟩
theorem shake_256s_sign_deterministic_paths : ∀ c s e, run shake_256s_sign_deterministic c s e = some (route shake_256s_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256s_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256s_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256s profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256s f.payload key (Spec.block Spec.shake_256s key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256s (Spec.withContext msg ctx) key (Spec.block Spec.shake_256s key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256s msg ctx key (Spec.block Spec.shake_256s key 2) :=
  sign_eq shake_256s_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256s_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256s m key (Spec.block Spec.shake_256s key 2)) f.payload_eq)) direct
def shake_256f_verify : Image := ⟨.verify,Spec.shake_256f.n,LinkedAppleVerifyBody.shake_256f_image.gate.param,LinkedAppleVerifyBody.shake_256f_image.gate.params,Spec.shake_256f.sigBytes,0x1000bf048,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xd0000300,0x91372000,0x97ffcf5f,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2dfc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x140005b5,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x94001168,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000ce7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9ad,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9a5,0xaa1403e0,0x9401979b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_256f_image.body,0x1000b4550,0x1000255a4⟩
theorem shake_256f_verify_paths : ∀ c s e, run shake_256f_verify c s e = some (route shake_256f_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_256f_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_256f_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_256f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_256f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_256f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_256f msg sig ctx pk :=
  verify_eq shake_256f_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_256f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_256f m sig pk) f.payload_eq)) direct
def shake_256f_slh_verify : Image := ⟨.verify,Spec.shake_256f.n,LinkedAppleVerifyBody.shake_256f_image.gate.param,LinkedAppleVerifyBody.shake_256f_image.gate.params,Spec.shake_256f.sigBytes,0x1000bee90,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
 0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xf0000300,0x91372000,0x97ffcfcd,0xa9417bfd,
 0x910083ff,0xd65f03c0],0x1000b2dfc,#[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000348,
 0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
 0xeb08009f,0x54000201,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xb4000262,0xf9000bb6,0xaa0503e3,
 0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
 0x140005b5,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
 0x910023e8,0xaa0003f7,0xaa0103e0,0xd2800001,0xaa0503e2,0xaa0603e3,0xaa0703f8,0x94001168,
 0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,0x94000ce7,
 0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fdc9ad,0xaa1403e0,0x17ffffe3,
 0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fdc9a5,0xaa1403e0,0x9401979b],0x1000b7458,frameWords,LinkedAppleVerifyBody.shake_256f_image.body,0x1000b4550,0x1000255a4⟩
theorem shake_256f_slh_verify_paths : ∀ c s e, run shake_256f_slh_verify c s e = some (route shake_256f_slh_verify.mode c s e) := by decide +kernel
/-- The framed route replays the internal verifier. The context route is taken by
the `shake_verify_ctx` contract `direct`. -/
theorem shake_256f_slh_verify_eq {msg ctx sig pk out r fast} (f : Frame msg ctx)
    (pub : execute shake_256f_slh_verify msg ctx sig = some r)
    (core : Spec.ArmVerifyBody.run LinkedAppleVerifyBody.shake_256f_image = some out)
    (v : Spec.ArmVerifyBody.Callees Spec.shake_256f f.payload sig pk)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhVerifyInternal Spec.shake_256f (Spec.withContext msg ctx) sig pk) :
    verifyReturn r (Spec.ArmVerifyBody.returned v out) fast = Spec.slhVerify Spec.shake_256f msg sig ctx pk :=
  verify_eq shake_256f_slh_verify_paths rfl rfl pub (fun _ _ =>
    (LinkedAppleVerifyBody.shake_256f_eq core v).trans
      (congrArg (fun m => Spec.slhVerifyInternal Spec.shake_256f m sig pk) f.payload_eq)) direct
def shake_256f_sign : Image := ⟨.sign,Spec.shake_256f.n,LinkedInternalSigner.shake_256f.cfg.param,LinkedInternalSigner.shake_256f.cfg.params,Spec.shake_256f.sigBytes,0x1000beffc,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x91372000,
 0x52801006,0x17ffddc9],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256f.body,0x1000b396c,0x1000255a4⟩
theorem shake_256f_sign_paths : ∀ c s e, run shake_256f_sign c s e = some (route shake_256f_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256f_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256f_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256f msg ctx key rand :=
  sign_eq shake_256f_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256f m key rand) f.payload_eq)) direct
def shake_256f_slh_sign : Image := ⟨.sign,Spec.shake_256f.n,LinkedInternalSigner.shake_256f.cfg.param,LinkedInternalSigner.shake_256f.cfg.params,Spec.shake_256f.sigBytes,0x1000bf090,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x91372000,
 0x52801006,0x17ffdda4],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256f.body,0x1000b396c,0x1000255a4⟩
theorem shake_256f_slh_sign_paths : ∀ c s e, run shake_256f_slh_sign c s e = some (route shake_256f_slh_sign.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256f_slh_sign_eq {msg ctx key rand out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256f_slh_sign msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256f f.payload key rand)
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256f (Spec.withContext msg ctx) key rand) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256f msg ctx key rand :=
  sign_eq shake_256f_slh_sign_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256f m key rand) f.payload_eq)) direct
def shake_256f_sign_deterministic : Image := ⟨.deterministic,Spec.shake_256f.n,LinkedInternalSigner.shake_256f.cfg.param,LinkedInternalSigner.shake_256f.cfg.params,Spec.shake_256f.sigBytes,0x1000beef8,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
 0xad4204a0,0xad0007e0,0xf0000300,0x91372000,0x910003e7,0x52801006,0x97ffde05,0xa9427bfd,
 0x9100c3ff,0xd65f03c0],0x1000b6744,#[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000129,
 0x92800009,0xf9000109,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,
 0xb40000e2,0xa9467bfd,0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0x17fff474,0xaa0803f8,
 0x910003e8,0xaa0003f4,0xaa0103e0,0xd2800001,0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,
 0xaa0503f7,0x94000324,0xa9408bf3,0x910063e8,0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,
 0xaa1503e5,0x97fffa8f,0x3cc183e0,0x3d800300,0xf94017e8,0xf9000b08,0xf94003e1,0xb4fffb61,
 0xaa1303e0,0x52800022,0x97fdbb66,0x17ffffd7,0xaa0003f4,0xf94003e1,0xb4000081,0xaa1303e0,
 0x52800022,0x97fdbb5f,0xaa1403e0,0x94018955],0x1000b7458,frameWords,LinkedInternalSigner.shake_256f.body,0x1000b396c,0x1000255a4⟩
theorem shake_256f_sign_deterministic_paths : ∀ c s e, run shake_256f_sign_deterministic c s e = some (route shake_256f_sign_deterministic.mode c s e) := by decide +kernel
/-- The framed route replays the internal signer. The context route is taken by
the `shake_sign_ctx` contract `direct`. -/
theorem shake_256f_sign_deterministic_eq {msg ctx key out r sig fast} (f : Frame msg ctx) (profile : Fin 4)
    (pub : execute shake_256f_sign_deterministic msg ctx sig = some r)
    (core : Spec.ArmInternalSigner.run LinkedInternalSigner.shake_256f profile = some out)
    (v : Spec.ArmInternalSigner.Callees Spec.shake_256f f.payload key (Spec.block Spec.shake_256f key 2))
    (direct : ctx.length ≤ 255 → msg ≠ [] → fast = Spec.slhSignInternal Spec.shake_256f (Spec.withContext msg ctx) key (Spec.block Spec.shake_256f key 2)) :
    signReturn r (Spec.ArmInternalSigner.materialize v out) fast = Spec.slhSign Spec.shake_256f msg ctx key (Spec.block Spec.shake_256f key 2) :=
  sign_eq shake_256f_sign_deterministic_paths (by decide) pub (fun _ _ =>
    (LinkedInternalSigner.shake_256f_eq profile core v).trans
      (congrArg (fun m => Spec.slhSignInternal Spec.shake_256f m key (Spec.block Spec.shake_256f key 2)) f.payload_eq)) direct
theorem wrongContext : run {shake_128s_verify with dispatchWords := shake_128s_verify.dispatchWords.set! 25 0xaa1403e5} true true false ≠
    some (route shake_128s_verify.mode true true false) := by decide +kernel
theorem wrongSignatureLength : run {shake_128s_verify with dispatchWords := shake_128s_verify.dispatchWords.set! 16 0xeb08007f} true true false ≠
    some (route shake_128s_verify.mode true true false) := by decide +kernel
theorem wrongFastMessage : run {shake_128s_verify with dispatchWords := shake_128s_verify.dispatchWords.set! 23 0xaa0103e3} true true false ≠
    some (route shake_128s_verify.mode true true false) := by decide +kernel
theorem wrongForwardedKey : run {shake_128s_sign with words := shake_128s_sign.words.set! 1 0xaa0303e5} true true false ≠
    some (route shake_128s_sign.mode true true false) := by decide +kernel
theorem wrongSeed : run {shake_128s_sign_deterministic with words := shake_128s_sign_deterministic.words.set! 8 0x3dc00ca0} true true false ≠
    some (route shake_128s_sign_deterministic.mode true true false) := by decide +kernel
#print axioms shake_128s_verify_eq
#print axioms shake_256f_sign_deterministic_eq
end LinkedApplePure
