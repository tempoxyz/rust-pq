/- SHA2-192 and SHA2-256 keygen dispatch, call blocks and wrappers in the pinned harness. -/
import Harness.Main.Code

namespace Harness.Main
open Arm64 ProofLib.ProgramReflection ProofLib.GenDecodes

gen_concrete_fetches hmainSha2Wide Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [(0x238, 0x23c), (0x700, 0x718), (0x1fb08, 0x1fb18), (0x298, 0x29c), (0x75c, 0x774), (0x1fa68, 0x1fa78), (0x178, 0x17c), (0x648, 0x660), (0x1fbdc, 0x1fbec), (0x3b8, 0x3bc), (0x870, 0x888), (0x1fb1c, 0x1fb2c), (0x1fa7c, 0x1fb04), (0x1fb30, 0x1fbd8), (0x17158, 0x17158), (0x17230, 0x17230)]

def dispS2Words : List (BitVec 32) := [0x7100051f#32, 0x54002621#32]

theorem dispS2_hasCode : Harness.Text.mainProg.hasCode 0x213018#64 dispS2Words :=
  Harness.Text.mainProg_hasWords 142 2 _ rfl (by decide +kernel)

def kgcallS2Words : List (BitVec 32) := [0x35002468#32, 0xf101217f#32, 0x54003a21#32, 0x910003e0#32, 0x910203e1#32, 0x94007cfd#32, 0x140000b3#32]

theorem kgcallS2_hasCode : Harness.Text.mainProg.hasCode 0x2134e0#64 kgcallS2Words :=
  Harness.Text.mainProg_hasWords 448 7 _ rfl (by decide +kernel)

def wrapS2Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528000e0#32, 0x52800121#32, 0x17ffffd9#32]

theorem wrapS2_hasCode : Harness.Text.mainProg.hasCode 0x2328e8#64 wrapS2Words :=
  Harness.Text.mainProg_hasWords 32450 5 _ rfl (by decide +kernel)

def dispS3Words : List (BitVec 32) := [0x7100051f#32, 0x54002601#32]

theorem dispS3_hasCode : Harness.Text.mainProg.hasCode 0x213078#64 dispS3Words :=
  Harness.Text.mainProg_hasWords 166 2 _ rfl (by decide +kernel)

def kgcallS3Words : List (BitVec 32) := [0x35002408#32, 0xf101217f#32, 0x540037c1#32, 0x910003e0#32, 0x910203e1#32, 0x94007cbe#32, 0x1400009c#32]

theorem kgcallS3_hasCode : Harness.Text.mainProg.hasCode 0x21353c#64 kgcallS3Words :=
  Harness.Text.mainProg_hasWords 471 7 _ rfl (by decide +kernel)

def wrapS3Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x528002c0#32, 0x52800061#32, 0x14000001#32]

theorem wrapS3_hasCode : Harness.Text.mainProg.hasCode 0x232848#64 wrapS3Words :=
  Harness.Text.mainProg_hasWords 32410 5 _ rfl (by decide +kernel)

def dispS4Words : List (BitVec 32) := [0x7100051f#32, 0x54002661#32]

theorem dispS4_hasCode : Harness.Text.mainProg.hasCode 0x212f58#64 dispS4Words :=
  Harness.Text.mainProg_hasWords 94 2 _ rfl (by decide +kernel)

def kgcallS4Words : List (BitVec 32) := [0x35002528#32, 0xf101817f#32, 0x54003ee1#32, 0x910003e0#32, 0x910203e1#32, 0x94007d60#32, 0x140000c1#32]

theorem kgcallS4_hasCode : Harness.Text.mainProg.hasCode 0x213428#64 kgcallS4Words :=
  Harness.Text.mainProg_hasWords 402 7 _ rfl (by decide +kernel)

def wrapS4Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x52800100#32, 0x52800101#32, 0x17ffffd1#32]

theorem wrapS4_hasCode : Harness.Text.mainProg.hasCode 0x2329bc#64 wrapS4Words :=
  Harness.Text.mainProg_hasWords 32503 5 _ rfl (by decide +kernel)

def dispS5Words : List (BitVec 32) := [0x7100051f#32, 0x540025a1#32]

theorem dispS5_hasCode : Harness.Text.mainProg.hasCode 0x213198#64 dispS5Words :=
  Harness.Text.mainProg_hasWords 238 2 _ rfl (by decide +kernel)

def kgcallS5Words : List (BitVec 32) := [0x350022e8#32, 0xf101817f#32, 0x540030a1#32, 0x910003e0#32, 0x910203e1#32, 0x94007ca6#32, 0x14000037#32]

theorem kgcallS5_hasCode : Harness.Text.mainProg.hasCode 0x213650#64 kgcallS5Words :=
  Harness.Text.mainProg_hasWords 540 7 _ rfl (by decide +kernel)

def wrapS5Words : List (BitVec 32) := [0xaa0103e3#32, 0xaa0003e2#32, 0x52800220#32, 0x52800081#32, 0x14000001#32]

theorem wrapS5_hasCode : Harness.Text.mainProg.hasCode 0x2328fc#64 wrapS5Words :=
  Harness.Text.mainProg_hasWords 32455 5 _ rfl (by decide +kernel)

def bodyS24Words : List (BitVec 32) := [0xd100c3ff#32, 0xf90013fe#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0x79400d09#32, 0x7940090a#32, 0xaa0803eb#32, 0x7940010c#32, 0x78408d6d#32, 0x2a094149#32, 0x7940050a#32, 0x7940150e#32, 0x79402510#32, 0x78410d11#32, 0x79400d6f#32, 0x7940096b#32, 0xaa0a418a#32, 0x79400d0c#32, 0x79400908#32, 0xaa0e41ad#32, 0x2a0f416b#32, 0xaa098149#32, 0xaa10422a#32, 0x2a0c4108#32, 0xaa0203e3#32, 0x910023e2#32, 0xaa0b81ab#32, 0xaa088148#32, 0xa900afe9#32, 0xf9000fe8#32, 0x97ffdd98#32, 0xf94013fe#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem bodyS24_hasCode : Harness.Text.mainProg.hasCode 0x23285c#64 bodyS24Words :=
  Harness.Text.mainProg_hasWords 32415 35 _ rfl (by decide +kernel)

def bodyS32Words : List (BitVec 32) := [0xd100c3ff#32, 0xf90013fe#32, 0xd0008088#32, 0x91190908#32, 0xaa0303e4#32, 0xaa0803ed#32, 0x79400d09#32, 0x7940090a#32, 0x7940050b#32, 0x7940010c#32, 0x7940150e#32, 0x78408daf#32, 0x2a094149#32, 0xaa0b418a#32, 0x79400dac#32, 0x794009ad#32, 0xaa0e41eb#32, 0xaa0803ee#32, 0xaa0203e3#32, 0x78410dcf#32, 0x79402510#32, 0x79403512#32, 0x78418d02#32, 0x79400dd1#32, 0x794009ce#32, 0x2a0c41ac#32, 0x79400d0d#32, 0x79400908#32, 0xaa098149#32, 0xaa1041ea#32, 0x2a1141ce#32, 0xaa0c816b#32, 0xaa12404c#32, 0x2a0d4108#32, 0x910003e2#32, 0xaa0e814a#32, 0xa9002fe9#32, 0xaa088188#32, 0xa90123ea#32, 0x97ffdd99#32, 0xf94013fe#32, 0x9100c3ff#32, 0xd65f03c0#32]

theorem bodyS32_hasCode : Harness.Text.mainProg.hasCode 0x232910#64 bodyS32Words :=
  Harness.Text.mainProg_hasWords 32460 43 _ rfl (by decide +kernel)

def tailS24Words : List (BitVec 32) := [0x14000001#32]

theorem tailS24_hasCode : Harness.Text.mainProg.hasCode 0x229f38#64 tailS24Words :=
  Harness.Text.mainProg_hasWords 23638 1 _ rfl (by decide +kernel)

def tailS32Words : List (BitVec 32) := [0x14000001#32]

theorem tailS32_hasCode : Harness.Text.mainProg.hasCode 0x22a010#64 tailS32Words :=
  Harness.Text.mainProg_hasWords 23692 1 _ rfl (by decide +kernel)

end Harness.Main
