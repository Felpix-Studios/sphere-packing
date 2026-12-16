import CountGramLit
import CountGramCalc
import CountGramSound
import CountSeedNext
import CountSeedRow
import FourCreditShortProof
import CountSeedBasis2
import CountSeedFixedProof
import CountSeedRowProof
import CountSeedGood
import CountSeedDataMassEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramMassEs6
noncomputable section
def G0 : List Nat := [0x3ffffffffc210e10b26e14a3a1f0fa0000000000000000000007fffffffbd1e955d446b0f55824298000000000000000000000ffffffff2569b3a39d95516145d6d800000000000000000000200000001399c2739ba6976aea348680000000000000000000040000000574e872aa09079879a4379000000000000000000000,
0x3fffffffeece044cbb951019c16df60000000000000000000007fffffff8b17a8356d020b9cbb1634000000000000000000000ffffffffa950d100570a7b9954557400000000000000000000200000001c48d085f51bca3ddf7b1900000000000000000000040000000273384e7374d2ed5d4690d000000000000000000000,
0x40000000011c7f3de8763455d93337000000000000000000000800000001fb6d7c24245e5937c11f20000000000000000000010000000092542a2f453b00a673aaea000000000000000000001ffffffff52a1a200ae14f732a8aae8000000000000000000003fffffffc95a6ce8e76554585175b6000000000000000000000,
0x400000001705102af4dd7f6077d7f80000000000000000000008000000132f3e75bf4e147ae6f0d98000000000000000000001000000003f6daf84848bcb26f823e4000000000000000000001fffffffe2c5ea0d5b4082e72ec58d0000000000000000000003fffffffde8f4aaea23587aac1214c000000000000000000000,
0x40000000716410e9ef86b0a86ac055c00000000000000000000800000002e0a2055e9bafec0efaff0000000000000000000001000000000471fcf7a1d8d15764ccdc000000000000000000001ffffffff76702265dca880ce0b6fb0000000000000000000003ffffffffc210e10b26e14a3a1f0fa000000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,86,179⟩
def G0_root : List D4.Gram.Root := [⟨0x4000000000000000000000000000000000000000000008000000000000000000000000000000000000000000010000000000000000000000000000000000000000000020000000000000000000000000000000000000000000065600f3ba08c5f86dd177e,0x65600f3ba08c5f86dd177e00000000000000000000000800000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x165600f3ba08c5f86dd177e⟩,
⟨0x400000000000000000000000000000000000000000000800000000000000000000000000000000000000000001000000000000000000000000000000000000000000002c7c18dad32f90bfd2b4e40000000000000000000000050c81d81bdc88085e8378e,0x50c81d81bdc88085e8378e00000000000000000000000b1f0636b4cbe42ff4ad39000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x169c04f376427a2058da156⟩,
⟨0x400000000000000000000000000000000000000000000800000000000000000000000000000000000000000001178dc3a7ec1e4fd5a71df4000000000000000000000020eb0a5f0277df093f00c600000000000000000000000289b3073d71893982fd8ac,0x289b3073d71893982fd8ac0000000000000000000000083ac297c09df7c24fc031800000000000000000000001178dc3a7ec1e4fd5a71df400000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x13054b61bd70fe5a017a1b5⟩,
⟨0x400000000000000000000000000000000000000000000cc2747d1f67d8944844b8800000000000000000000000eb933f8af890fb4252676400000000000000000000001215236e8a33f788ee099d0000000000000000000000031af3cec2d9cf8aef98d06,0x31af3cec2d9cf8aef98d060000000000000000000000048548dba28cfde23b8267400000000000000000000000eb933f8af890fb4252676400000000000000000000003309d1f47d9f62512112e2000000000000000000000004000000000000000000000,0x136d1f794fb67eb33ac5fdd⟩,
⟨0x695a8ed7e8c80001e7099000000000000000000000000837dd6681f228e9a520bde00000000000000000000000fe199a448dc25ab96787ec00000000000000000000001b0c332feaf0ef03b42a56000000000000000000000003e57c90d16a171324c0a6d,0x3e57c90d16a171324c0a6d000000000000000000000006c30ccbfabc3bc0ed0a95800000000000000000000000fe199a448dc25ab96787ec000000000000000000000020df759a07c8a3a69482f780000000000000000000000695a8ed7e8c80001e70990,0x15f10100a084d2d371e5093⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x800000000736d4a69e048697ad21d940000000000000000000100000000042c7dfeb181dc124c2d32800000000000000000001ffffffffd7efe561801e5cf439df9e00000000000000000000400000000c260eaac4ab0dcbf7c5c6200000000000000000000,
0x7fffffffff524adb5e1ab1f7fdd65480000000000000000000100000000075c3e53af587a4b430654000000000000000000002000000006b3550af91e2cac2869652800000000000000000003ffffffffafdfcac3003cb9e873bf3c00000000000000000000,
0x7ffffffff54b24ba03ffc7d3a98d7cc0000000000000000000100000000e3025701d01b11063de6c2000000000000000000002000000000eb87ca75eb0f496860ca80000000000000000000040000000010b1f7fac607704930b4ca00000000000000000000,
0x80000000662c41f28619d60e0fee04880000000000000000000ffffffffea96497407ff8fa7531af9800000000000000000001fffffffffd492b6d786ac7dff759520000000000000000000040000000039b6a534f02434bd690eca00000000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,85,177⟩
def G1_root : List D4.Gram.Root := [⟨0x10000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002df12512409212697d3c43,0x16f8928920490934be9e218000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x8df12512409212697d3c43⟩,
⟨0x100000000000000000000000000000000000000000000800000000000000000000000000000000000000000005aef9fbdb8001f4134d0c200000000000000000000001a40be7f8f5995106ae732,0xd205f3fc7acca8835739900000000000000000000000b5df3f7b70003e8269a1840000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x87b88e5e6b59a4b1054f93⟩,
⟨0x100000000000000000000000000000000000000000000f7f48acd1d3368fe31227c00000000000000000000004564ddf0da9df2cdeee8ee000000000000000000000021328dd99549c0130beff8,0x109946eccaa4e00985f7fc000000000000000000000008ac9bbe1b53be59bddd1dc00000000000000000000007bfa45668e99b47f18913e00000000000000000000002000000000000000000000,0xa1e21f8549e593b98fad0e⟩,
⟨0x1e0a47631480806ba1e4d980000000000000000000000736c8288492e8ae6dda394000000000000000000000042ba0cc35f44dc59b6bc9200000000000000000000002423b9669d3a679f38f070,0x1211dcb34e9d33cf9c78380000000000000000000000085741986be89b8b36d7924000000000000000000000039b64144249745736ed1ca00000000000000000000003c148ec6290100d743c9b3,0x9e706f308829795d0f8151⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7ffffffff176731bc40ca900333dc3300000000000000000000fffffffffcdd99b2420a9cab8ae070400000000000000000001ffffffffde5edb5321d339747f145820000000000000000000400000000a231c7ad54a387dc8e269360000000000000000000,
0x8000000003b2279172a8db01bf339aa00000000000000000001000000000668f606007b0904d0255e000000000000000000002000000004d6ab1187059668f7336bf400000000000000000003ffffffffbcbdb6a643a672e8fe28b040000000000000000000,
0x7ffffffffcb0e6b8d18c19b087fb9d10000000000000000000100000000a05180c412ce5d1b8a62eb400000000000000000002000000000cd1ec0c00f61209a04abc000000000000000000003fffffffff37666c9082a72ae2b81c100000000000000000000,
0x800000004d831fad5667bbd15346a7800000000000000000000fffffffff961cd71a31833610ff73a200000000000000000002000000000ec89e45caa36c06fcce6a800000000000000000003ffffffff8bb398de2065480199ee1980000000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,85,177⟩
def G2_root : List D4.Gram.Root := [⟨0x10000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002cbc4d91a9734e7e0eff3e,0x165e26c8d4b9a73f077f9f0000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x8cbc4d91a9734e7e0eff3e⟩,
⟨0x100000000000000000000000000000000000000000000800000000000000000000000000000000000000000005688a43aeb4323d20986b000000000000000000000001ab803cb1a68e80f8613a2,0xd5c01e58d347407c309d100000000000000000000000ad114875d68647a4130d600000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x85fc55e8900a79f88ad6fa⟩,
⟨0x100000000000000000000000000000000000000000000e4f4da180127402adc32bc000000000000000000000043a0e5a8264b04ff04eed800000000000000000000001f03fb38afb75fcda178de,0xf81fd9c57dbafe6d0bc6f000000000000000000000008741cb504c9609fe09ddb00000000000000000000000727a6d0c0093a0156e195e00000000000000000000002000000000000000000000,0x9a11a492c326b257dafcf9⟩,
⟨0x1b893345dca7cdd368cec8000000000000000000000007adb284e07d52e2586a66400000000000000000000003cb00fce0c74dcfcdc737e000000000000000000000016de43002ac7c71660d833,0xb6f21801563e38b306c198000000000000000000000079601f9c18e9b9f9b8e6fc00000000000000000000003d6d942703ea9712c3533200000000000000000000003712668bb94f9ba6d19d90,0x8aff7b866c471cc502591b⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x40000000204d6aaf3389257a8b04f3100000000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,85,173⟩
def G3_root : List D4.Gram.Root := [⟨0x36bbece3022ed4f0949315,0x36bbece3022ed4f0949315,0x36bbece3022ed4f0949315⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramMassEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramMassEs6
noncomputable section
theorem G0_psd : D4.Zonal.PSD (Finset.range 5) (fun i j => (D4.Gram.entry 202 G0 i j : ℝ)) :=
  D4.Gram.psd (p:=G0_params) (G:=G0) (Z:=G0_root) G0_shape (D4.Gram.join (k:=4) (m:=1) G0_part0 G0_part4)

#print axioms G0_psd
theorem G1_psd : D4.Zonal.PSD (Finset.range 4) (fun i j => (D4.Gram.entry 202 G1 i j : ℝ)) :=
  D4.Gram.psd (p:=G1_params) (G:=G1) (Z:=G1_root) G1_shape G1_part0

#print axioms G1_psd
theorem G2_psd : D4.Zonal.PSD (Finset.range 4) (fun i j => (D4.Gram.entry 202 G2 i j : ℝ)) :=
  D4.Gram.psd (p:=G2_params) (G:=G2) (Z:=G2_root) G2_shape G2_part0

#print axioms G2_psd
theorem G3_psd : D4.Zonal.PSD (Finset.range 1) (fun i j => (D4.Gram.entry 202 G3 i j : ℝ)) :=
  D4.Gram.psd (p:=G3_params) (G:=G3) (Z:=G3_root) G3_shape G3_part0

#print axioms G3_psd
end
end D4.Seed.GramMassEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C00
noncomputable section
open B200 GramMassEs6
def R : List Int := seedRows% 5 G0 V
theorem L0 : rangeOK (walkOK G0 5 V R) 0 5 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 5 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 5 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 5 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C20
noncomputable section
open B220 GramMassEs6
def R : List Int := seedRows% 4 G1 V
theorem L0 : rangeOK (walkOK G1 4 V R) 0 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 4 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 4 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 4 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C21
noncomputable section
open B221 GramMassEs6
def R : List Int := seedRows% 4 G1 V
theorem L0 : rangeOK (walkOK G1 4 V R) 0 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 4 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 4 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 4 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C30
noncomputable section
open B230 GramMassEs6
def R : List Int := seedRows% 4 G2 V
theorem L0 : rangeOK (walkOK G2 4 V R) 0 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 4 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 4 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 4 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C31
noncomputable section
open B231 GramMassEs6
def R : List Int := seedRows% 4 G2 V
theorem L0 : rangeOK (walkOK G2 4 V R) 0 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 4 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 4 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 4 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C32
noncomputable section
open B232 GramMassEs6
def R : List Int := seedRows% 4 G2 V
theorem L0 : rangeOK (walkOK G2 4 V R) 0 4 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 4 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 4 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 4 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C40
noncomputable section
open B240 GramMassEs6
def R : List Int := seedRows% 1 G3 V
theorem L0 : rangeOK (walkOK G3 1 V R) 0 1 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 1 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 1 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 1 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C41
noncomputable section
open B241 GramMassEs6
def R : List Int := seedRows% 1 G3 V
theorem L0 : rangeOK (walkOK G3 1 V R) 0 1 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 1 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 1 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 1 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C42
noncomputable section
open B242 GramMassEs6
def R : List Int := seedRows% 1 G3 V
theorem L0 : rangeOK (walkOK G3 1 V R) 0 1 = true := by decide +kernel
def y0 : Int := seedEval% 384 2 2 P0 R
def e0 : Int := (S1.quick 384 6 2 bias 2 (rvec 1 R))
theorem eq0 : e0 = y0 := by decide +kernel
theorem ok0 : Run 384 2 bias 1 R 2 P0 y0 :=
  (Run.quickSource 384 2 bias 1 R 2 S1).finish eq0
#print axioms L0
#print axioms ok0
end
end D4.Seed.PayMassEs6C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEs6C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEs6C42
namespace D4.Quartet.Cache.MassEs6
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayMassEs6C00.positive_piece PayMassEs6C20.positive_piece) (Nonnegative.add PayMassEs6C21.positive_piece PayMassEs6C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayMassEs6C31.positive_piece PayMassEs6C32.positive_piece) (Nonnegative.add PayMassEs6C40.positive_piece (Nonnegative.add PayMassEs6C41.positive_piece PayMassEs6C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassEs6
