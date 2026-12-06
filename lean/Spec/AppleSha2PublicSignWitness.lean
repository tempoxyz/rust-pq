import Spec.ArmSha2PublicSign
import Spec.AppleSha2InternalSignerWitness
import Spec.AppleSegmentedFrameWitness
namespace LinkedAppleSha2PublicSign
open Spec.ArmSha2PublicSign
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def frame : Array Nat := #[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xaa0303f6,0xaa0203f7,
0xaa0103f4,0xaa0003f5,0xaa0803f3,0x52800028,0xa900a3ff,0xf9000fff,0x910023e0,0x940148e7,
0xf9400be8,0x3900011f,0x52800028,0xf9000fe8,0xf94007e8,0xf100051f,0x54000061,0x910023e0,
0x940148de,0xf9400be8,0x39000516,0x52800048,0xf9000fe8,0xf94007e9,0xd1000928,0xeb0802df,
0x54000408,0x52800048,0xb4000116,0xf9400be9,0x8b080120,0xaa1703e1,0xaa1603e2,0x94014b77,
0xf9400fe8,0xf94007e9,0x8b160101,0xcb010128,0xf9000fe1,0xeb08029f,0x54000348,0xb40000f4,
0xf9400be8,0x8b010100,0xaa1503e1,0xaa1403e2,0x94014b6a,0xf9400fe1,0x8b140028,0x3cc083e0,
0x3d800260,0xf9000a68,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,0xd65f03c0,
0x910023e0,0x52800041,0xaa1603e2,0x52800023,0x52800024,0x94013244,0xf9400fe8,0x17ffffdc,
0x910023e0,0xaa1403e2,0x52800023,0x52800024,0x9401323d,0xf9400fe1,0x17ffffe2,0xaa0003f3,
0xf94007e1,0xb4000081,0xf9400be0,0x52800022,0x97fd7cd4,0xaa1303e0,0x94014aca]
def dispatch16 : Array Nat := #[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000089,
0x92800009,0xf9000109,0x14000025,0xf10ffc5f,0x540000e9,0xa9467bfd,0xa9454ff4,0xa94457f6,
0xa9435ff8,0x9101c3ff,0x140000a5,0xaa0803f8,0x910003e8,0xaa0003f4,0xaa0103e0,0xaa0203e1,
0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,0xaa0503f7,0x94000bb9,0xa9408bf3,0x910063e8,
0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,0xaa1503e5,0x97fff8cd,0x3cc183e0,0x3d800300,
0xf94017e8,0xf9000b08,0xf94003e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd88d0,0xa9467bfd,
0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,0xaa0003f4,0xf94003e1,0xb4000081,
0xaa1303e0,0x52800022,0x97fd88c4,0xaa1403e0,0x940156ba]
def sha2_128s_sign : Image := ⟨Spec.sha2_128s.n,false,0x1000c6ddc,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x900002e0,0x910a2000,
0x52800806,0x17fff0eb],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128s.body,LinkedSegmentedFrame.sha2_128s.entry,0x1000255a4⟩
theorem sha2_128s_sign_checked (valid short : Bool) : run sha2_128s_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_128s_slh_sign : Image := ⟨Spec.sha2_128s.n,false,0x1000c6e70,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x900002e0,0x910a2000,
0x52800806,0x17fff0c6],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128s.body,LinkedSegmentedFrame.sha2_128s.entry,0x1000255a4⟩
theorem sha2_128s_slh_sign_checked (valid short : Bool) : run sha2_128s_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_128s_sign_deterministic : Image := ⟨Spec.sha2_128s.n,true,0x1000c6cfc,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0x3dc008a0,0x3d8003e0,0x900002e0,0x910a2000,0x910003e7,0x52800806,0x97fff11e,0xa9417bfd,
0x910083ff,0xd65f03c0],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128s.body,LinkedSegmentedFrame.sha2_128s.entry,0x1000255a4⟩
theorem sha2_128s_sign_deterministic_checked (valid short : Bool) : run sha2_128s_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_128f_sign : Image := ⟨Spec.sha2_128f.n,false,0x1000c114c,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x90000300,0x91396000,
0x52800806,0x1400080f],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128f.body,LinkedSegmentedFrame.sha2_128f.entry,0x1000255a4⟩
theorem sha2_128f_sign_checked (valid short : Bool) : run sha2_128f_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_128f_slh_sign : Image := ⟨Spec.sha2_128f.n,false,0x1000c11e0,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0x90000300,0x91396000,
0x52800806,0x140007ea],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128f.body,LinkedSegmentedFrame.sha2_128f.entry,0x1000255a4⟩
theorem sha2_128f_slh_sign_checked (valid short : Bool) : run sha2_128f_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_128f_sign_deterministic : Image := ⟨Spec.sha2_128f.n,true,0x1000c106c,#[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0x3dc008a0,0x3d8003e0,0x90000300,0x91396000,0x910003e7,0x52800806,0x94000842,0xa9417bfd,
0x910083ff,0xd65f03c0],0x1000c31ac,dispatch16,LinkedSha2InternalSigner.sha2_128f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_128f.body,LinkedSegmentedFrame.sha2_128f.entry,0x1000255a4⟩
theorem sha2_128f_sign_deterministic_checked (valid short : Bool) : run sha2_128f_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def dispatch24 : Array Nat := #[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000089,
0x92800009,0xf9000109,0x14000025,0xf10ffc5f,0x540000e9,0xa9467bfd,0xa9454ff4,0xa94457f6,
0xa9435ff8,0x9101c3ff,0x1400024d,0xaa0803f8,0x910003e8,0xaa0003f4,0xaa0103e0,0xaa0203e1,
0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,0xaa0503f7,0x94000b7c,0xa9408bf3,0x910063e8,
0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,0xaa1503e5,0x97fff9c7,0x3cc183e0,0x3d800300,
0xf94017e8,0xf9000b08,0xf94003e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd8893,0xa9467bfd,
0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,0xaa0003f4,0xf94003e1,0xb4000081,
0xaa1303e0,0x52800022,0x97fd8887,0xaa1403e0,0x9401567d]
def sha2_192s_sign : Image := ⟨Spec.sha2_192s.n,false,0x1000bf220,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x91368000,
0x52800c06,0x14001017],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192s.body,LinkedSegmentedFrame.sha2_192s.entry,0x1000255a4⟩
theorem sha2_192s_sign_checked (valid short : Bool) : run sha2_192s_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_192s_slh_sign : Image := ⟨Spec.sha2_192s.n,false,0x1000bf2b4,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x91368000,
0x52800c06,0x14000ff2],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192s.body,LinkedSegmentedFrame.sha2_192s.entry,0x1000255a4⟩
theorem sha2_192s_slh_sign_checked (valid short : Bool) : run sha2_192s_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_192s_sign_deterministic : Image := ⟨Spec.sha2_192s.n,true,0x1000bf120,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0x3dc00ca0,0x3d8003e0,0xf94020a9,0xf9000be9,0xd0000300,0x91368000,0x910003e7,0x52800c06,
0x94001050,0xa9427bfd,0x9100c3ff,0xd65f03c0],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192s.body,LinkedSegmentedFrame.sha2_192s.entry,0x1000255a4⟩
theorem sha2_192s_sign_deterministic_checked (valid short : Bool) : run sha2_192s_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_192f_sign : Image := ⟨Spec.sha2_192f.n,false,0x1000c7eac,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910c0000,
0x52800c06,0x17ffecf4],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192f.body,LinkedSegmentedFrame.sha2_192f.entry,0x1000255a4⟩
theorem sha2_192f_sign_checked (valid short : Bool) : run sha2_192f_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_192f_slh_sign : Image := ⟨Spec.sha2_192f.n,false,0x1000c7f40,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xf00002c0,0x910c0000,
0x52800c06,0x17ffeccf],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192f.body,LinkedSegmentedFrame.sha2_192f.entry,0x1000255a4⟩
theorem sha2_192f_slh_sign_checked (valid short : Bool) : run sha2_192f_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_192f_sign_deterministic : Image := ⟨Spec.sha2_192f.n,true,0x1000c7dac,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0x3dc00ca0,0x3d8003e0,0xf94020a9,0xf9000be9,0xf00002c0,0x910c0000,0x910003e7,0x52800c06,
0x97ffed2d,0xa9427bfd,0x9100c3ff,0xd65f03c0],0x1000c32a0,dispatch24,LinkedSha2InternalSigner.sha2_192f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_192f.body,LinkedSegmentedFrame.sha2_192f.entry,0x1000255a4⟩
theorem sha2_192f_sign_deterministic_checked (valid short : Bool) : run sha2_192f_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def dispatch32 : Array Nat := #[0xd101c3ff,0xa9035ff8,0xa90457f6,0xa9054ff4,0xa9067bfd,0x910183fd,0xf103fc9f,0x54000089,
0x92800009,0xf9000109,0x14000025,0xf10ffc5f,0x540000e9,0xa9467bfd,0xa9454ff4,0xa94457f6,
0xa9435ff8,0x9101c3ff,0x14000419,0xaa0803f8,0x910003e8,0xaa0003f4,0xaa0103e0,0xaa0203e1,
0xaa0303e2,0xaa0403e3,0xaa0703f5,0xaa0603f6,0xaa0503f7,0x94000b3f,0xa9408bf3,0x910063e8,
0xaa1403e0,0xaa1303e1,0xaa1703e3,0xaa1603e4,0xaa1503e5,0x97fffa9c,0x3cc183e0,0x3d800300,
0xf94017e8,0xf9000b08,0xf94003e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd8856,0xa9467bfd,
0xa9454ff4,0xa94457f6,0xa9435ff8,0x9101c3ff,0xd65f03c0,0xaa0003f4,0xf94003e1,0xb4000081,
0xaa1303e0,0x52800022,0x97fd884a,0xaa1403e0,0x94015640]
def sha2_256s_sign : Image := ⟨Spec.sha2_256s.n,false,0x1000bf448,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x9137c000,
0x52801006,0x14000fca],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256s.body,LinkedSegmentedFrame.sha2_256s.entry,0x1000255a4⟩
theorem sha2_256s_sign_checked (valid short : Bool) : run sha2_256s_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_256s_slh_sign : Image := ⟨Spec.sha2_256s.n,false,0x1000bf4dc,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd0000300,0x9137c000,
0x52801006,0x14000fa5],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256s.body,LinkedSegmentedFrame.sha2_256s.entry,0x1000255a4⟩
theorem sha2_256s_slh_sign_checked (valid short : Bool) : run sha2_256s_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_256s_sign_deterministic : Image := ⟨Spec.sha2_256s.n,true,0x1000bf344,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0xad4204a0,0xad0007e0,0xd0000300,0x9137c000,0x910003e7,0x52801006,0x94001006,0xa9427bfd,
0x9100c3ff,0xd65f03c0],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256s.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256s.body,LinkedSegmentedFrame.sha2_256s.entry,0x1000255a4⟩
theorem sha2_256s_sign_deterministic_checked (valid short : Bool) : run sha2_256s_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_256f_sign : Image := ⟨Spec.sha2_256f.n,false,0x1000c80d4,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd00002c0,0x910ca000,
0x52801006,0x17ffeca7],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256f.body,LinkedSegmentedFrame.sha2_256f.entry,0x1000255a4⟩
theorem sha2_256f_sign_checked (valid short : Bool) : run sha2_256f_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_256f_slh_sign : Image := ⟨Spec.sha2_256f.n,false,0x1000c8168,#[0xaa0503e7,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,0xd00002c0,0x910ca000,
0x52801006,0x17ffec82],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256f.body,LinkedSegmentedFrame.sha2_256f.entry,0x1000255a4⟩
theorem sha2_256f_slh_sign_checked (valid short : Bool) : run sha2_256f_slh_sign valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
def sha2_256f_sign_deterministic : Image := ⟨Spec.sha2_256f.n,true,0x1000c7fd0,#[0xd100c3ff,0xa9027bfd,0x910083fd,0xaa0403e5,0xaa0303e4,0xaa0203e3,0xaa0103e2,0xaa0003e1,
0xad4204a0,0xad0007e0,0xf00002c0,0x910ca000,0x910003e7,0x52801006,0x97ffece3,0xa9427bfd,
0x9100c3ff,0xd65f03c0],0x1000c3394,dispatch32,LinkedSha2InternalSigner.sha2_256f.cfg.param,0x1000c6104,frame,LinkedSha2InternalSigner.sha2_256f.body,LinkedSegmentedFrame.sha2_256f.entry,0x1000255a4⟩
theorem sha2_256f_sign_deterministic_checked (valid short : Bool) : run sha2_256f_sign_deterministic valid short = some (expected valid short) := by
  cases valid <;> cases short <;> decide +kernel
theorem wrongContextCutoff : run {sha2_128s_sign with dispatchWords := sha2_128s_sign.dispatchWords.modify 6 (· ^^^ 1024)} false true ≠
    some (expected false true) := by decide +kernel
theorem wrongMessageCutoff : run {sha2_128s_sign with dispatchWords := sha2_128s_sign.dispatchWords.modify 11 (· ^^^ 1024)} true false ≠
    some (expected true false) := by decide +kernel
theorem wrongSegmentTarget : run {sha2_128s_sign with dispatchWords := sha2_128s_sign.dispatchWords.modify 18 (· ^^^ 1)} true false ≠
    some (expected true false) := by decide +kernel
theorem wrongResult : run {sha2_128s_sign with dispatchWords := sha2_128s_sign.dispatchWords.modify 40 (· ^^^ 1024)} true true ≠
    some (expected true true) := by decide +kernel
theorem wrongSeed : run {sha2_128s_sign_deterministic with words := sha2_128s_sign_deterministic.words.modify 8 (· ^^^ 1024)} true false ≠
    some (expected true false) := by decide +kernel
end LinkedAppleSha2PublicSign
