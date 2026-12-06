import Spec.ArmSha2PublicVerify
import Spec.AppleSha2VerifyWitness
namespace LinkedAppleSha2PublicVerify
open Spec.ArmSha2PublicVerify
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
def dispatcher16 : Array Nat := #[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000368,
0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
0xeb08009f,0x54000221,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xf10ffc5f,0x54000269,0xf9000bb6,
0xaa0503e3,0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,
0x910183ff,0x14000fb1,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
0xd65f03c0,0x910023e8,0xaa0003f7,0xaa0103e0,0xaa0203e1,0xaa0503e2,0xaa0603e3,0xaa0703f8,
0x9400138f,0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,
0x94000559,0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fd90a9,0xaa1403e0,
0x17ffffe3,0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd90a1,0xaa1403e0,
0x94015e97]
def segmented16 : Array Nat := #[0xd10703ff,0xa9166ffc,0xa91767fa,0xa9185ff8,0xa91957f6,0xa91a4ff4,0xa91b7bfd,0x9106c3fd,
0xaa0603f7,0xf940001c,0x2943d015,0x1b155293,0x2942e409,0xa90483e9,0x8b1c0728,0x91000d0a,
0x9b094d48,0x9b087388,0xeb0800df,0x54000e81,0xaa0203eb,0xf9400ba2,0xf1003c5f,0x540019e9,
0xf1007c5f,0x54001a49,0xf1003eff,0x54001aa9,0xaa0503fa,0xaa0403e5,0xaa0303e4,0xaa0103e6,
0x3dc000e0,0x3d800be0,0xaa0703e3,0xa9c16068,0xa90123ea,0x910163e8,0xf9402bf6,0xaa1603e0,
0xaa1a03e1,0xaa0703fb,0xaa0703e2,0xaa0b03e7,0x97fffe8c,0xa94623f1,0x528000e9,0x1b1426a9,
0x53037d24,0xb94012c9,0x4b190129,0x11001d2a,0x53037d4a,0x8b040156,0xeb0802df,0xf9001ff1,
0x540017c8,0xaa1a03e0,0xd280000b,0x340000ea,0x8b04022c,0xaa0a03ed,0x3840158e,0xaa0b21cb,
0xf10005ad,0x54ffffa1,0x11001f2c,0x53037d8c,0xb04015a,0x8b0c0356,0xeb0802df,0x54001688,
0x9b137f82,0x91004056,0x4b0903e8,0x9ac82169,0x9ac82533,0xf90007fc,0xd2800009,0x340000cc,
0x8b1a0228,0x3840150a,0xaa092149,0xf100058c,0x54ffffa1,0xd2800008,0x910243f4,0xd2c0006a,
0xa9072bf3,0x9240172a,0xf90023ea,0x9280000a,0x2910ffff,0x9ad9215c,0xa3c0139,0xb90083f9,
0x3dc00be0,0x6e200800,0x6f00e401,0xad0487e0,0xad0587e1,0x910243ea,0xb00002a9,0x3dc27520,
0xf00002cc,0x913a818c,0xb00002ab,0x3dc27961,0x1400000a,0x3ce87983,0x4ea28463,0x4ea11c22,
0x5e034002,0x5e035020,0x4ea21c41,0xaa0d03e8,0xf10041bf,0x54000280,0x9240050e,0x3cee7942,
0x9100050d,0xf100311f,0x54fffe62,0x924005af,0x3cef7943,0x4ea21c44,0x5e282864,0x5100050f,
0xd27f01d0,0x3cf07943,0x924005ef,0x3cef7945,0x5e056064,0x3cae7944,0x17ffffe7,0x52800000,
0x1400004d,0x3dc27961,0x4ea18441,0x3dc27522,0x4ea28400,0x6f00e402,0xad048be2,0xad058be2,
0x3dc00362,0x3d8037e1,0xad028a80,0xf00004c3,0x91282063,0x5280021a,0xb100445f,0x54000948,
0xf90013f8,0xeb1602f8,0x540008e3,0xd102c3a8,0xaa0003f5,0x91004001,0x910243e5,0x9101c3e6,
0xf9402be0,0xf9401fe3,0x97ffe85b,0x3dc01e80,0x3d802280,0xf94027e8,0x34000448,0xd280001a,
0xd280001b,0xf90003f8,0x8b1602b5,0xa940a7e8,0x9b087d36,0xd10243b7,0xb81783bb,0xf81703b3,
0xf80142ff,0xf800c2ff,0xab1a02c8,0x54000542,0xeb18011f,0x54000508,0xd101c3a8,0x8b1a02a2,
0xd10283a4,0x910243e5,0xd10243a6,0xf9402be0,0xaa1903e1,0xaa1603e3,0x97ffe005,0x3dc02e80,
0x3d802280,0xa3c0279,0xa94423e9,0x9ac92673,0x9100077b,0x8b16035a,0xeb1b011f,0x54fffce1,
0xa97623a9,0xf9400fea,0xeb0a013f,0xf94013e9,0xfa490100,0x1a9f17e0,0xf9402fe1,0xb40000c1,
0xaa0003f3,0xf9401fe0,0x52800022,0x97fd8042,0xaa1303e0,0xa95b7bfd,0xa95a4ff4,0xa95957f6,
0xa9585ff8,0xa95767fa,0xa9566ffc,0x910703ff,0xd65f03c0,0x8b1a02d6,0xf00004c3,0x912a8063,
0xf94003f7,0xaa1a03e0,0xaa1603e1,0xaa1703e2,0x94014d86,0xd4200020,0xf00004c3,0x9123a063,
0xd2800000,0x52800201,0x94014d80,0xf00004c3,0x9123a063,0x52800200,0x52800401,0x94014d7b,
0xf00004c3,0x9123a063,0xd2800000,0x52800201,0xaa1703e2,0x94014d75,0xf00004c3,0x9128e063,
0xaa0403fa,0xaa0803f7,0x17ffffe7,0xf00004c3,0x91288063,0xaa0803f7,0x17ffffe3,0x14000001,
0xf9402fe1,0xf9401fe8,0xb40000c1,0xaa0003f3,0xaa0803e0,0x52800022,0x97fd800f,0xaa1303e0,
0x94014e05]
def sha2_128s_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x900002e0,0x910a2000,0x97ffe8ea,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_128s_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_128s_image,0x1000c6e28,sha2_128s_verifyWords,0x1000c1208,dispatcher16,0x1000c5150,segmented16,0x1000c4c30,0x1000c6104,frame⟩
def sha2_128s_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x900002e0,0x910a2000,0x97ffe94f,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_128s_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_128s_image,0x1000c6c94,sha2_128s_slh_verifyWords,0x1000c1208,dispatcher16,0x1000c5150,segmented16,0x1000c4c30,0x1000c6104,frame⟩
def sha2_128f_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x90000300,0x91396000,0x9400000e,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_128f_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_128f_image,0x1000c1198,sha2_128f_verifyWords,0x1000c1208,dispatcher16,0x1000c5150,segmented16,0x1000c4c30,0x1000c6104,frame⟩
def sha2_128f_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800408,0xf90003e8,0x90000300,0x91396000,0x94000073,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_128f_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_128f_image,0x1000c1004,sha2_128f_slh_verifyWords,0x1000c1208,dispatcher16,0x1000c5150,segmented16,0x1000c4c30,0x1000c6104,frame⟩
def dispatcher24 : Array Nat := #[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000368,
0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
0xeb08009f,0x54000221,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xf10ffc5f,0x54000269,0xf9000bb6,
0xaa0503e3,0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,
0x910183ff,0x14001071,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
0xd65f03c0,0x910023e8,0xaa0003f7,0xaa0103e0,0xaa0203e1,0xaa0503e2,0xaa0603e3,0xaa0703f8,
0x94001346,0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,
0x94000614,0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fd9060,0xaa1403e0,
0x17ffffe3,0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd9058,0xaa1403e0,
0x94015e4e]
def segmented24 : Array Nat := #[0xd10583ff,0xa9106ffc,0xa91167fa,0xa9125ff8,0xa91357f6,0xa9144ff4,0xa9157bfd,0x910543fd,
0xaa0603f7,0xf940001c,0x2943e019,0x1b196313,0x2942ec08,0x8b1c0769,0x91000d29,0x9b084d28,
0x9b087388,0xeb0800df,0x54000d01,0xaa0703f4,0xaa0203e7,0xf9400ba2,0xf1005c5f,0x54000d89,
0x3dc00280,0x3d8007e0,0xf9400a88,0xf90013e8,0xf100bc5f,0x54000d69,0xf1005eff,0x54000dc9,
0xaa0503f6,0xaa0403e5,0xaa0303e4,0xaa0103e6,0xaa0003f5,0x9100c3e8,0x91006283,0xaa1603e1,
0xaa1403e2,0x97fffded,0xa943a3ef,0x528000e9,0x1b182729,0x53037d38,0xb94012a9,0x4b1b0129,
0x11001d2a,0x53037d4a,0x8b18015a,0xeb08035f,0xf90007ef,0x54000bc8,0xd280000b,0x340000ea,
0x8b1801ec,0xaa0a03ed,0x3840158e,0xaa0b21cb,0xf10005ad,0x54ffffa1,0x11001f6c,0x53037d8c,
0xb180140,0x8b0c001a,0xeb08035f,0x54000a88,0x4b0903e8,0x9ac82169,0x9ac82539,0xd2800008,
0x340000cc,0x8b0001e9,0x3840152a,0xaa082148,0xf100058c,0x54ffffa1,0x92800009,0x9adb2129,
0xd2c0006a,0xa904abf9,0xa29011b,0x290bffff,0xb9005bfb,0x9101a3e8,0x910043e0,0x97fe66f6,
0x9b137f82,0x9100605a,0xf00004c3,0x91282063,0x52800300,0xb100645f,0x54000788,0xeb1a02fc,
0x54000743,0xd101c3a8,0x910062c1,0x9101a3e5,0x910123e6,0xaa1503e0,0xf94007e3,0xaa1803e4,
0x97ffe78d,0xd101c3a1,0x8b1a02c2,0x9101a3e4,0x91006287,0xaa1503e0,0xaa1c03e3,0xaa1903e5,
0xaa1b03e6,0x940004ba,0xf9401be1,0xb4000101,0xaa0003f3,0xf94007e0,0x52800022,0x97fd7f95,
0xaa1303e0,0x14000002,0x52800000,0xa9557bfd,0xa9544ff4,0xa95357f6,0xa9525ff8,0xa95167fa,
0xa9506ffc,0x910583ff,0xd65f03c0,0xf00004c3,0x9123a063,0xd2800000,0x52800301,0x94014cda,
0xf00004c3,0x9123a063,0x52800300,0x52800601,0x94014cd5,0xf00004c3,0x9123a063,0xd2800000,
0x52800301,0xaa1703e2,0x94014ccf,0xf00004c3,0x9128e063,0xaa1803e0,0x14000003,0xf00004c3,
0x91288063,0xaa0803f7,0xaa1a03e1,0xaa1703e2,0x94014cc5,0xd4200020,0xf9401be1,0xb40000c1,
0xaa0003f3,0xf94007e0,0x52800022,0x97fd7f69,0xaa1303e0,0x94014d5f]
def sha2_192s_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xd0000300,0x91368000,0x94000822,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_192s_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_192s_image,0x1000bf26c,sha2_192s_verifyWords,0x1000c132c,dispatcher24,0x1000c5574,segmented24,0x1000c4dcc,0x1000c6104,frame⟩
def sha2_192s_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xd0000300,0x91368000,0x9400088f,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_192s_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_192s_image,0x1000bf0b8,sha2_192s_slh_verifyWords,0x1000c132c,dispatcher24,0x1000c5574,segmented24,0x1000c4dcc,0x1000c6104,frame⟩
def sha2_192f_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xf00002c0,0x910c0000,0x97ffe4ff,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_192f_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_192f_image,0x1000c7ef8,sha2_192f_verifyWords,0x1000c132c,dispatcher24,0x1000c5574,segmented24,0x1000c4dcc,0x1000c6104,frame⟩
def sha2_192f_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800608,0xf90003e8,0xf00002c0,0x910c0000,0x97ffe56c,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_192f_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_192f_image,0x1000c7d44,sha2_192f_slh_verifyWords,0x1000c132c,dispatcher24,0x1000c5574,segmented24,0x1000c4dcc,0x1000c6104,frame⟩
def dispatcher32 : Array Nat := #[0xd10183ff,0xa9025ff8,0xa90357f6,0xa9044ff4,0xa9057bfd,0x910143fd,0xf103fcdf,0x54000368,
0xf9400008,0x2943a40a,0x1b0a2529,0x2942ac0a,0x8b08056b,0x91000d6b,0x9b0a2569,0x9b092108,
0xeb08009f,0x54000221,0xaa0303f5,0xaa0403f4,0xf9400bb6,0xf10ffc5f,0x54000269,0xf9000bb6,
0xaa0503e3,0xaa0603e4,0xaa1503e5,0xaa1403e6,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,
0x910183ff,0x140010ce,0x52800000,0xa9457bfd,0xa9444ff4,0xa94357f6,0xa9425ff8,0x910183ff,
0xd65f03c0,0x910023e8,0xaa0003f7,0xaa0103e0,0xaa0203e1,0xaa0503e2,0xaa0603e3,0xaa0703f8,
0x940012fd,0xa9410bf3,0xaa1703e0,0xaa1303e1,0xaa1503e3,0xaa1403e4,0xaa1803e5,0xaa1603e6,
0x94000678,0xf94007e1,0xb4fffd21,0xaa0003f4,0xaa1303e0,0x52800022,0x97fd9017,0xaa1403e0,
0x17ffffe3,0xaa0003f4,0xf94007e1,0xb4000081,0xaa1303e0,0x52800022,0x97fd900f,0xaa1403e0,
0x94015e05]
def segmented32 : Array Nat := #[0xd105c3ff,0xa9116ffc,0xa91267fa,0xa9135ff8,0xa91457f6,0xa9154ff4,0xa9167bfd,0x910583fd,
0xaa0603f7,0xf940001c,0x2943e019,0x1b196313,0x2942ec08,0x8b1c0769,0x91000d29,0x9b084d28,
0x9b087388,0xeb0800df,0x54000cc1,0xaa0703f4,0xaa0203e7,0xf9400ba2,0xf1007c5f,0x54000d49,
0xad400680,0xad0087e0,0xf100fc5f,0x54000d69,0xf1007eff,0x54000dc9,0xaa0503f6,0xaa0403e5,
0xaa0303e4,0xaa0103e6,0xaa0003f5,0x9100c3e8,0x91008283,0xaa1603e1,0xaa1403e2,0x97fffdc0,
0xa943a3ef,0x528000e9,0x1b182729,0x53037d38,0xb94012a9,0x4b1b0129,0x11001d2a,0x53037d4a,
0x8b18015a,0xeb08035f,0xf90007ef,0x54000bc8,0xd280000b,0x340000ea,0x8b1801ec,0xaa0a03ed,
0x3840158e,0xaa0b21cb,0xf10005ad,0x54ffffa1,0x11001f6c,0x53037d8c,0xb180140,0x8b0c001a,
0xeb08035f,0x54000a88,0x4b0903e8,0x9ac82169,0x9ac82539,0xd2800008,0x340000cc,0x8b0001e9,
0x3840152a,0xaa082148,0xf100058c,0x54ffffa1,0x92800009,0x9adb2129,0xd2c0006a,0xa904abf9,
0xa29011b,0x290bffff,0xb9005bfb,0x9101a3e8,0x910043e0,0x97fe66ca,0x9b137f82,0x9100805a,
0xf00004c3,0x91282063,0x52800400,0xb100845f,0x54000788,0xeb1a02fc,0x54000743,0xd101e3a8,
0x910082c1,0x9101a3e5,0x910123e6,0xaa1503e0,0xf94007e3,0xaa1803e4,0x97ffe6ea,0xd101e3a1,
0x8b1a02c2,0x9101a3e4,0x91008287,0xaa1503e0,0xaa1c03e3,0xaa1903e5,0xaa1b03e6,0x94000466,
0xf9401be1,0xb4000101,0xaa0003f3,0xf94007e0,0x52800022,0x97fd7ef1,0xaa1303e0,0x14000002,
0x52800000,0xa9567bfd,0xa9554ff4,0xa95457f6,0xa9535ff8,0xa95267fa,0xa9516ffc,0x9105c3ff,
0xd65f03c0,0xf00004c3,0x9123a063,0xd2800000,0x52800401,0x94014c36,0xf00004c3,0x9123a063,
0x52800400,0x52800801,0x94014c31,0xf00004c3,0x9123a063,0xd2800000,0x52800401,0xaa1703e2,
0x94014c2b,0xf00004c3,0x9128e063,0xaa1803e0,0x14000003,0xf00004c3,0x91288063,0xaa0803f7,
0xaa1a03e1,0xaa1703e2,0x94014c21,0xd4200020,0xf9401be1,0xb40000c1,0xaa0003f3,0xf94007e0,
0x52800022,0x97fd7ec5,0xaa1303e0,0x94014cbb]
def sha2_256s_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xd0000300,0x9137c000,0x940007e1,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_256s_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_256s_image,0x1000bf494,sha2_256s_verifyWords,0x1000c1450,dispatcher32,0x1000c580c,segmented32,0x1000c4fa8,0x1000c6104,frame⟩
def sha2_256s_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xd0000300,0x9137c000,0x9400084f,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_256s_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_256s_image,0x1000bf2dc,sha2_256s_slh_verifyWords,0x1000c1450,dispatcher32,0x1000c580c,segmented32,0x1000c4fa8,0x1000c6104,frame⟩
def sha2_256f_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xd00002c0,0x910ca000,0x97ffe4be,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_256f_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_256f_image,0x1000c8120,sha2_256f_verifyWords,0x1000c1450,dispatcher32,0x1000c580c,segmented32,0x1000c4fa8,0x1000c6104,frame⟩
def sha2_256f_slh_verifyWords : Array Nat := #[0xd10083ff,0xa9017bfd,0x910043fd,0xaa0603e7,0xaa0503e6,0xaa0403e5,0xaa0303e4,0xaa0203e3,
0xaa0103e2,0xaa0003e1,0x52800808,0xf90003e8,0xf00002c0,0x910ca000,0x97ffe52c,0xa9417bfd,
0x910083ff,0xd65f03c0]
def sha2_256f_slh_verify : Image := ⟨LinkedAppleSha2VerifyBody.sha2_256f_image,0x1000c7f68,sha2_256f_slh_verifyWords,0x1000c1450,dispatcher32,0x1000c580c,segmented32,0x1000c4fa8,0x1000c6104,frame⟩
theorem sha2_128s_verify_paths (c m s : Bool) : run sha2_128s_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_128s_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_128s (input msg ctx choices) sig pk) :
    verified (a := sha2_128s_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_128s msg sig ctx pk) :=
  valid_eq sha2_128s_verify_paths LinkedAppleSha2VerifyBody.sha2_128s_checked (by decide) v
theorem sha2_128s_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_128s.sigBytes) (core : Bool) :
    (evaluate sha2_128s_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_128s msg sig ctx pk) :=
  malformed_eq sha2_128s_verify_paths msg ctx sig pk h core
theorem sha2_128s_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_128s_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_128s_verify_paths msg ctx sig h
theorem sha2_128s_slh_verify_paths (c m s : Bool) : run sha2_128s_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_128s_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_128s (input msg ctx choices) sig pk) :
    verified (a := sha2_128s_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_128s msg sig ctx pk) :=
  valid_eq sha2_128s_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_128s_checked (by decide) v
theorem sha2_128s_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_128s.sigBytes) (core : Bool) :
    (evaluate sha2_128s_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_128s msg sig ctx pk) :=
  malformed_eq sha2_128s_slh_verify_paths msg ctx sig pk h core
theorem sha2_128s_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_128s_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_128s_slh_verify_paths msg ctx sig h
theorem sha2_128f_verify_paths (c m s : Bool) : run sha2_128f_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_128f_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_128f (input msg ctx choices) sig pk) :
    verified (a := sha2_128f_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_128f msg sig ctx pk) :=
  valid_eq sha2_128f_verify_paths LinkedAppleSha2VerifyBody.sha2_128f_checked (by decide) v
theorem sha2_128f_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_128f.sigBytes) (core : Bool) :
    (evaluate sha2_128f_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_128f msg sig ctx pk) :=
  malformed_eq sha2_128f_verify_paths msg ctx sig pk h core
theorem sha2_128f_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_128f_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_128f_verify_paths msg ctx sig h
theorem sha2_128f_slh_verify_paths (c m s : Bool) : run sha2_128f_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_128f_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_128f (input msg ctx choices) sig pk) :
    verified (a := sha2_128f_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_128f msg sig ctx pk) :=
  valid_eq sha2_128f_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_128f_checked (by decide) v
theorem sha2_128f_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_128f.sigBytes) (core : Bool) :
    (evaluate sha2_128f_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_128f msg sig ctx pk) :=
  malformed_eq sha2_128f_slh_verify_paths msg ctx sig pk h core
theorem sha2_128f_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_128f_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_128f_slh_verify_paths msg ctx sig h
theorem sha2_192s_verify_paths (c m s : Bool) : run sha2_192s_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_192s_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_192s (input msg ctx choices) sig pk) :
    verified (a := sha2_192s_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_192s msg sig ctx pk) :=
  valid_eq sha2_192s_verify_paths LinkedAppleSha2VerifyBody.sha2_192s_checked (by decide) v
theorem sha2_192s_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_192s.sigBytes) (core : Bool) :
    (evaluate sha2_192s_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_192s msg sig ctx pk) :=
  malformed_eq sha2_192s_verify_paths msg ctx sig pk h core
theorem sha2_192s_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_192s_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_192s_verify_paths msg ctx sig h
theorem sha2_192s_slh_verify_paths (c m s : Bool) : run sha2_192s_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_192s_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_192s (input msg ctx choices) sig pk) :
    verified (a := sha2_192s_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_192s msg sig ctx pk) :=
  valid_eq sha2_192s_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_192s_checked (by decide) v
theorem sha2_192s_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_192s.sigBytes) (core : Bool) :
    (evaluate sha2_192s_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_192s msg sig ctx pk) :=
  malformed_eq sha2_192s_slh_verify_paths msg ctx sig pk h core
theorem sha2_192s_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_192s_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_192s_slh_verify_paths msg ctx sig h
theorem sha2_192f_verify_paths (c m s : Bool) : run sha2_192f_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_192f_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_192f (input msg ctx choices) sig pk) :
    verified (a := sha2_192f_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_192f msg sig ctx pk) :=
  valid_eq sha2_192f_verify_paths LinkedAppleSha2VerifyBody.sha2_192f_checked (by decide) v
theorem sha2_192f_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_192f.sigBytes) (core : Bool) :
    (evaluate sha2_192f_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_192f msg sig ctx pk) :=
  malformed_eq sha2_192f_verify_paths msg ctx sig pk h core
theorem sha2_192f_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_192f_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_192f_verify_paths msg ctx sig h
theorem sha2_192f_slh_verify_paths (c m s : Bool) : run sha2_192f_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_192f_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_192f (input msg ctx choices) sig pk) :
    verified (a := sha2_192f_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_192f msg sig ctx pk) :=
  valid_eq sha2_192f_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_192f_checked (by decide) v
theorem sha2_192f_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_192f.sigBytes) (core : Bool) :
    (evaluate sha2_192f_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_192f msg sig ctx pk) :=
  malformed_eq sha2_192f_slh_verify_paths msg ctx sig pk h core
theorem sha2_192f_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_192f_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_192f_slh_verify_paths msg ctx sig h
theorem sha2_256s_verify_paths (c m s : Bool) : run sha2_256s_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_256s_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_256s (input msg ctx choices) sig pk) :
    verified (a := sha2_256s_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_256s msg sig ctx pk) :=
  valid_eq sha2_256s_verify_paths LinkedAppleSha2VerifyBody.sha2_256s_checked (by decide) v
theorem sha2_256s_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_256s.sigBytes) (core : Bool) :
    (evaluate sha2_256s_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_256s msg sig ctx pk) :=
  malformed_eq sha2_256s_verify_paths msg ctx sig pk h core
theorem sha2_256s_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_256s_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_256s_verify_paths msg ctx sig h
theorem sha2_256s_slh_verify_paths (c m s : Bool) : run sha2_256s_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_256s_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_256s (input msg ctx choices) sig pk) :
    verified (a := sha2_256s_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_256s msg sig ctx pk) :=
  valid_eq sha2_256s_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_256s_checked (by decide) v
theorem sha2_256s_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_256s.sigBytes) (core : Bool) :
    (evaluate sha2_256s_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_256s msg sig ctx pk) :=
  malformed_eq sha2_256s_slh_verify_paths msg ctx sig pk h core
theorem sha2_256s_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_256s_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_256s_slh_verify_paths msg ctx sig h
theorem sha2_256f_verify_paths (c m s : Bool) : run sha2_256f_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_256f_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_256f (input msg ctx choices) sig pk) :
    verified (a := sha2_256f_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_256f msg sig ctx pk) :=
  valid_eq sha2_256f_verify_paths LinkedAppleSha2VerifyBody.sha2_256f_checked (by decide) v
theorem sha2_256f_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_256f.sigBytes) (core : Bool) :
    (evaluate sha2_256f_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_256f msg sig ctx pk) :=
  malformed_eq sha2_256f_verify_paths msg ctx sig pk h core
theorem sha2_256f_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_256f_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_256f_verify_paths msg ctx sig h
theorem sha2_256f_slh_verify_paths (c m s : Bool) : run sha2_256f_slh_verify c m s = some (route c m s) := by
  cases c <;> cases m <;> cases s <;> decide +kernel
theorem sha2_256f_slh_verify_eq {msg ctx sig pk : Spec.Bytes} {choices : Fin 8}
    (v : Spec.ArmSha2Verify.Callees Spec.sha2_256f (input msg ctx choices) sig pk) :
    verified (a := sha2_256f_slh_verify) (choices := choices) (msg := msg) (ctx := ctx) v = some (Spec.slhVerify Spec.sha2_256f msg sig ctx pk) :=
  valid_eq sha2_256f_slh_verify_paths LinkedAppleSha2VerifyBody.sha2_256f_checked (by decide) v
theorem sha2_256f_slh_verify_malformed (msg ctx sig pk : Spec.Bytes) (h : sig.length ≠ Spec.sha2_256f.sigBytes) (core : Bool) :
    (evaluate sha2_256f_slh_verify msg ctx sig).map (fun r => verdictOf r core) = some (Spec.slhVerify Spec.sha2_256f msg sig ctx pk) :=
  malformed_eq sha2_256f_slh_verify_paths msg ctx sig pk h core
theorem sha2_256f_slh_verify_contextRejected (msg ctx sig : Spec.Bytes) (h : ctx.length > 255) : evaluate sha2_256f_slh_verify msg ctx sig = some .contextRejected :=
  oversized_ctx sha2_256f_slh_verify_paths msg ctx sig h
theorem contextBound_mutation : run { sha2_128s_verify with dispatchWords := dispatcher16.set! 6 (dispatcher16[6]! ^^^ 1024) } true true true ≠ some .framed := by decide +kernel
theorem signatureBound_mutation : run { sha2_128s_verify with dispatchWords := dispatcher16.set! 16 (dispatcher16[16]! ^^^ 65536) } true true true ≠ some .framed := by decide +kernel
theorem messageBound_mutation : run { sha2_128s_verify with dispatchWords := dispatcher16.set! 21 (dispatcher16[21]! ^^^ 1024) } true true true ≠ some .framed := by decide +kernel
theorem framedSignature_mutation : run { sha2_128s_verify with dispatchWords := dispatcher16.set! 52 (dispatcher16[52]! ^^^ 65536) } true true true ≠ some .framed := by decide +kernel
theorem segmentedCtx_mutation : run { sha2_128s_verify with segmentedWords := segmented16.set! 28 (segmented16[28]! ^^^ 65536) } true false true ≠ some .segmented := by decide +kernel
theorem segmentedSeed_mutation : run { sha2_128s_verify with segmentedWords := segmented16.set! 118 (segmented16[118]! ^^^ 4096) } true false true ≠ some .segmented := by decide +kernel
theorem rootCompare_mutation : run { sha2_128s_verify with segmentedWords := segmented16.set! 208 (segmented16[208]! ^^^ 65536) } true false true ≠ some .segmented := by decide +kernel
#print axioms sha2_128s_verify_eq
#print axioms sha2_192s_verify_eq
#print axioms sha2_256s_verify_eq
end LinkedAppleSha2PublicVerify
