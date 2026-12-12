/-
SLH-DSA signing: the harness dispatch, public API wrapper and stdout path.
The underlying signer and context builder run on the same text as these steps.
-/
import Spec.SlhDsa
import Harness.Main.Entry
import Harness.Main.Steps
open Arm64 ProofLib ProofLib.ProgramReflection ProofLib.GenDecodes KeccakBin.Round

namespace Harness.Main.Sign

gen_concrete_fetches hmainS Harness.Text.textProg_tree Harness.Text.mainProg_fetch_addr 0x212de0 [
  (0xa8, 0xf4),
  (0x358, 0x3a4),
  (0x238, 0x284),
  (0x298, 0x2e4),
  (0x178, 0x1c4),
  (0x3b8, 0x404),
  (0x418, 0x464),
  (0x2f8, 0x344),
  (0x4d8, 0x524),
  (0x1d8, 0x224),
  (0x478, 0x4c4),
  (0x118, 0x164),
  (0x528, 0x538),
  (0x21460, 0x21498),
  (0x21424, 0x2145c),
  (0x214d8, 0x21510),
  (0x2149c, 0x214d4),
  (0x21550, 0x21588),
  (0x21514, 0x2154c),
  (0x212f8, 0x21330),
  (0x212bc, 0x212f4),
  (0x21370, 0x213a8),
  (0x21334, 0x2136c),
  (0x213e8, 0x21420),
  (0x213ac, 0x213e4),
  (0x1568, 0x1568),
  (0x90d4, 0x90d4),
  (0x10328, 0x10328),
  (0x1f678, 0x1f678),
  (0x1f67c, 0x1f67c),
  (0x1f680, 0x1f680)]

def sdispatch0Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002721#32, 0xf101053f#32, 0x540027c9#32, 0xd1014928#32, 0xb100411f#32,
   0x540027e2#32, 0xb4002848#32, 0xd0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x54002823#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x940084de#32, 0xf94003e8#32,
   0xb100051f#32, 0x540021a1#32]

theorem sdispatch0_hasCode : Harness.Text.mainProg.hasCode 0x212e88#64 sdispatch0Words :=
  Harness.Text.mainProg_hasWords 42 20 _ rfl (by decide +kernel)

def sdispatch1Words : List (BitVec 32) :=
  [0x7100051f#32, 0x540025c1#32, 0xf101053f#32, 0x54002669#32, 0xd1014928#32, 0xb100411f#32,
   0x54002682#32, 0xb40026e8#32, 0xb0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x540026c3#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x94008423#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000c21#32]

theorem sdispatch1_hasCode : Harness.Text.mainProg.hasCode 0x213138#64 sdispatch1Words :=
  Harness.Text.mainProg_hasWords 214 20 _ rfl (by decide +kernel)

def sdispatch2Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002621#32, 0xf101853f#32, 0x540026c9#32, 0xd101e928#32, 0xb100611f#32,
   0x540026e2#32, 0xb4002748#32, 0xb0008188#32, 0x395ae903#32, 0xd101ed28#32, 0xeb030102#32,
   0x54002723#32, 0x8b030148#32, 0x910003e0#32, 0x9101ed01#32, 0x94008498#32, 0xf94003e8#32,
   0xb100051f#32, 0x54001521#32]

theorem sdispatch2_hasCode : Harness.Text.mainProg.hasCode 0x213018#64 sdispatch2Words :=
  Harness.Text.mainProg_hasWords 142 20 _ rfl (by decide +kernel)

def sdispatch3Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002601#32, 0xf101853f#32, 0x540026a9#32, 0xd101e928#32, 0xb100611f#32,
   0x540026c2#32, 0xb4002728#32, 0xb0008188#32, 0x395ae903#32, 0xd101ed28#32, 0xeb030102#32,
   0x54002703#32, 0x8b030148#32, 0x910003e0#32, 0x9101ed01#32, 0x94008471#32, 0xf94003e8#32,
   0xb100051f#32, 0x54001221#32]

theorem sdispatch3_hasCode : Harness.Text.mainProg.hasCode 0x213078#64 sdispatch3Words :=
  Harness.Text.mainProg_hasWords 166 20 _ rfl (by decide +kernel)

def sdispatch4Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002661#32, 0xf102053f#32, 0x54002709#32, 0xd1028928#32, 0xb100811f#32,
   0x54002722#32, 0xb4002788#32, 0xd0008188#32, 0x395b8903#32, 0xd1028d28#32, 0xeb030102#32,
   0x54002763#32, 0x8b030148#32, 0x910003e0#32, 0x91028d01#32, 0x940084e6#32, 0xf94003e8#32,
   0xb100051f#32, 0x54001b21#32]

theorem sdispatch4_hasCode : Harness.Text.mainProg.hasCode 0x212f58#64 sdispatch4Words :=
  Harness.Text.mainProg_hasWords 94 20 _ rfl (by decide +kernel)

def sdispatch5Words : List (BitVec 32) :=
  [0x7100051f#32, 0x540025a1#32, 0xf102053f#32, 0x54002649#32, 0xd1028928#32, 0xb100811f#32,
   0x54002662#32, 0xb40026c8#32, 0xb0008188#32, 0x395b8903#32, 0xd1028d28#32, 0xeb030102#32,
   0x540026a3#32, 0x8b030148#32, 0x910003e0#32, 0x91028d01#32, 0x94008447#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000921#32]

theorem sdispatch5_hasCode : Harness.Text.mainProg.hasCode 0x213198#64 sdispatch5Words :=
  Harness.Text.mainProg_hasWords 238 20 _ rfl (by decide +kernel)

def sdispatch6Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002581#32, 0xf101053f#32, 0x54002749#32, 0xd1014928#32, 0xb100411f#32,
   0x54002762#32, 0xb40027c8#32, 0xb0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x540027a3#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x940083a8#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000621#32]

theorem sdispatch6_hasCode : Harness.Text.mainProg.hasCode 0x2131f8#64 sdispatch6Words :=
  Harness.Text.mainProg_hasWords 262 20 _ rfl (by decide +kernel)

def sdispatch7Words : List (BitVec 32) :=
  [0x7100051f#32, 0x540025e1#32, 0xf101053f#32, 0x54002689#32, 0xd1014928#32, 0xb100411f#32,
   0x540026a2#32, 0xb4002708#32, 0xb0008188#32, 0x395a4903#32, 0xd1014d28#32, 0xeb030102#32,
   0x540026e3#32, 0x8b030148#32, 0x910003e0#32, 0x91014d01#32, 0x940083e1#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000f21#32]

theorem sdispatch7_hasCode : Harness.Text.mainProg.hasCode 0x2130d8#64 sdispatch7Words :=
  Harness.Text.mainProg_hasWords 190 20 _ rfl (by decide +kernel)

def sdispatch8Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002781#32, 0xf101853f#32, 0x54002949#32, 0xd101e928#32, 0xb100611f#32,
   0x54002962#32, 0xb40029c8#32, 0xb0008188#32, 0x395ae903#32, 0xd101ed28#32, 0xeb030102#32,
   0x540029a3#32, 0x8b030148#32, 0x910003e0#32, 0x9101ed01#32, 0x94008396#32, 0xf94003e8#32,
   0xb100051f#32, 0x540000e0#32]

theorem sdispatch8_hasCode : Harness.Text.mainProg.hasCode 0x2132b8#64 sdispatch8Words :=
  Harness.Text.mainProg_hasWords 310 20 _ rfl (by decide +kernel)

def sdispatch9Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002641#32, 0xf101853f#32, 0x540026e9#32, 0xd101e928#32, 0xb100611f#32,
   0x54002702#32, 0xb4002768#32, 0xd0008188#32, 0x395ae903#32, 0xd101ed28#32, 0xeb030102#32,
   0x54002743#32, 0x8b030148#32, 0x910003e0#32, 0x9101ed01#32, 0x94008447#32, 0xf94003e8#32,
   0xb100051f#32, 0x54001821#32]

theorem sdispatch9_hasCode : Harness.Text.mainProg.hasCode 0x212fb8#64 sdispatch9Words :=
  Harness.Text.mainProg_hasWords 118 20 _ rfl (by decide +kernel)

def sdispatch10Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002681#32, 0xf102053f#32, 0x54002849#32, 0xd1028928#32, 0xb100811f#32,
   0x54002862#32, 0xb40028c8#32, 0xb0008188#32, 0x395b8903#32, 0xd1028d28#32, 0xeb030102#32,
   0x540028a3#32, 0x8b030148#32, 0x910003e0#32, 0x91028d01#32, 0x940083cc#32, 0xf94003e8#32,
   0xb100051f#32, 0x54000321#32]

theorem sdispatch10_hasCode : Harness.Text.mainProg.hasCode 0x213258#64 sdispatch10Words :=
  Harness.Text.mainProg_hasWords 286 20 _ rfl (by decide +kernel)

def sdispatch11Words : List (BitVec 32) :=
  [0x7100051f#32, 0x54002681#32, 0xf102053f#32, 0x54002729#32, 0xd1028928#32, 0xb100811f#32,
   0x54002742#32, 0xb40027a8#32, 0xd0008188#32, 0x395b8903#32, 0xd1028d28#32, 0xeb030102#32,
   0x54002783#32, 0x8b030148#32, 0x910003e0#32, 0x91028d01#32, 0x94008495#32, 0xf94003e8#32,
   0xb100051f#32, 0x54001e21#32]

theorem sdispatch11_hasCode : Harness.Text.mainProg.hasCode 0x212ef8#64 sdispatch11Words :=
  Harness.Text.mainProg_hasWords 70 20 _ rfl (by decide +kernel)

def swriteWords : List (BitVec 32) :=
  [0xa94087e0#32, 0x9400038d#32, 0xaa1f03e0#32, 0x52800bc8#32, 0xd4000001#32]

theorem swrite_hasCode : Harness.Text.mainProg.hasCode 0x213308#64 swriteWords :=
  Harness.Text.mainProg_hasWords 330 5 _ rfl (by decide +kernel)

def sapi0Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff882#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61e81#32, 0x9100c3ff#32, 0x17ff8034#32]

theorem sapi0_hasCode : Harness.Text.mainProg.hasCode 0x234240#64 sapi0Words :=
  Harness.Text.mainProg_hasWords 34072 15 _ rfl (by decide +kernel)

def sapi1Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff891#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61f21#32, 0x9100c3ff#32, 0x17ff8043#32]

theorem sapi1_hasCode : Harness.Text.mainProg.hasCode 0x234204#64 sapi1Words :=
  Harness.Text.mainProg_hasWords 34057 15 _ rfl (by decide +kernel)

def sapi2Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911aec63#32,
   0x910023e0#32, 0x97fff864#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61d41#32, 0x9100c3ff#32, 0x17ff9ef1#32]

theorem sapi2_hasCode : Harness.Text.mainProg.hasCode 0x2342b8#64 sapi2Words :=
  Harness.Text.mainProg_hasWords 34102 15 _ rfl (by decide +kernel)

def sapi3Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911aec63#32,
   0x910023e0#32, 0x97fff873#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61de1#32, 0x9100c3ff#32, 0x17ff9f00#32]

theorem sapi3_hasCode : Harness.Text.mainProg.hasCode 0x23427c#64 sapi3Words :=
  Harness.Text.mainProg_hasWords 34087 15 _ rfl (by decide +kernel)

def sapi4Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911b8c63#32,
   0x910023e0#32, 0x97fff846#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61c01#32, 0x9100c3ff#32, 0x17ffbb68#32]

theorem sapi4_hasCode : Harness.Text.mainProg.hasCode 0x234330#64 sapi4Words :=
  Harness.Text.mainProg_hasWords 34132 15 _ rfl (by decide +kernel)

def sapi5Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911b8c63#32,
   0x910023e0#32, 0x97fff855#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e61ca1#32, 0x9100c3ff#32, 0x17ffbb77#32]

theorem sapi5_hasCode : Harness.Text.mainProg.hasCode 0x2342f4#64 sapi5Words :=
  Harness.Text.mainProg_hasWords 34117 15 _ rfl (by decide +kernel)

def sapi6Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff8dc#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e629c1#32, 0x9100c3ff#32, 0x17fff8d2#32]

theorem sapi6_hasCode : Harness.Text.mainProg.hasCode 0x2340d8#64 sapi6Words :=
  Harness.Text.mainProg_hasWords 33982 15 _ rfl (by decide +kernel)

def sapi7Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911a4c63#32,
   0x910023e0#32, 0x97fff8eb#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e62a61#32, 0x9100c3ff#32, 0x17fff8e1#32]

theorem sapi7_hasCode : Harness.Text.mainProg.hasCode 0x23409c#64 sapi7Words :=
  Harness.Text.mainProg_hasWords 33967 15 _ rfl (by decide +kernel)

def sapi8Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911aec63#32,
   0x910023e0#32, 0x97fff8be#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e62881#32, 0x9100c3ff#32, 0x17fff8b5#32]

theorem sapi8_hasCode : Harness.Text.mainProg.hasCode 0x234150#64 sapi8Words :=
  Harness.Text.mainProg_hasWords 34012 15 _ rfl (by decide +kernel)

def sapi9Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911aec63#32,
   0x910023e0#32, 0x97fff8cd#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e62921#32, 0x9100c3ff#32, 0x17fff8c4#32]

theorem sapi9_hasCode : Harness.Text.mainProg.hasCode 0x234114#64 sapi9Words :=
  Harness.Text.mainProg_hasWords 33997 15 _ rfl (by decide +kernel)

def sapi10Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911b8c63#32,
   0x910023e0#32, 0x97fff8a0#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e62741#32, 0x9100c3ff#32, 0x17fff898#32]

theorem sapi10_hasCode : Harness.Text.mainProg.hasCode 0x2341c8#64 sapi10Words :=
  Harness.Text.mainProg_hasWords 34042 15 _ rfl (by decide +kernel)

def sapi11Words : List (BitVec 32) :=
  [0xd100c3ff#32, 0xa9024ffe#32, 0xaa0303e4#32, 0xaa0003f3#32, 0x90008083#32, 0x911b8c63#32,
   0x910023e0#32, 0x97fff8af#32, 0xa9410fe2#32, 0xaa1303e0#32, 0xa9424ffe#32, 0xd503201f#32,
   0x10e627e1#32, 0x9100c3ff#32, 0x17fff8a7#32]

theorem sapi11_hasCode : Harness.Text.mainProg.hasCode 0x23418c#64 sapi11Words :=
  Harness.Text.mainProg_hasWords 34027 15 _ rfl (by decide +kernel)

def stail0Words : List (BitVec 32) :=
  [0x14000001#32]

theorem stail0_hasCode : Harness.Text.mainProg.hasCode 0x214348#64 stail0Words :=
  Harness.Text.mainProg_hasWords 1370 1 _ rfl (by decide +kernel)

def stail1Words : List (BitVec 32) :=
  [0x14000001#32]

theorem stail1_hasCode : Harness.Text.mainProg.hasCode 0x21beb4#64 stail1Words :=
  Harness.Text.mainProg_hasWords 9269 1 _ rfl (by decide +kernel)

def stail2Words : List (BitVec 32) :=
  [0x14000001#32]

theorem stail2_hasCode : Harness.Text.mainProg.hasCode 0x223108#64 stail2Words :=
  Harness.Text.mainProg_hasWords 16586 1 _ rfl (by decide +kernel)

def stail3Words : List (BitVec 32) :=
  [0x17ffdf24#32]

theorem stail3_hasCode : Harness.Text.mainProg.hasCode 0x232458#64 stail3Words :=
  Harness.Text.mainProg_hasWords 32158 1 _ rfl (by decide +kernel)

def stail4Words : List (BitVec 32) :=
  [0x17ffea78#32]

theorem stail4_hasCode : Harness.Text.mainProg.hasCode 0x23245c#64 stail4Words :=
  Harness.Text.mainProg_hasWords 32159 1 _ rfl (by decide +kernel)

def stail5Words : List (BitVec 32) :=
  [0x17fff484#32]

theorem stail5_hasCode : Harness.Text.mainProg.hasCode 0x232460#64 stail5Words :=
  Harness.Text.mainProg_hasWords 32160 1 _ rfl (by decide +kernel)

end Harness.Main.Sign
