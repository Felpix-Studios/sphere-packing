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
import CountSeedDataIIEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramIIEs6
noncomputable section
def G0 : List Nat := [0x3fffffff87ca6eac1e486a6820f15b8000000000000000000007ffffffbbca4a5bb060fab8cdffc50000000000000000000000fffffffd416bdd3a1121fa69ba91ae00000000000000000000200000006e28fdbc6c5247aaff92fe000000000000000000000400000016a07fcba4c3bb7eba56ac7800000000000000000000,
0x3fffffff9ebf0944b5283b2f290bb24000000000000000000007ffffffcb6b4fd5435bc62ad825bb8800000000000000000000fffffffe6240b8c6fc9495ac6764b0000000000000000000002000000071c908039af8766b60be4400000000000000000000040000000dc51fb78d8a48f55ff25fc000000000000000000000,
0x400000003604065a2596133fc1463840000000000000000000080000001fda42b5f56ddfc4a667008000000000000000000001000000015c11f853acf2d6f027c17e400000000000000000001fffffffcc481718df9292b58cec960000000000000000000003fffffff505af74e84487e9a6ea46b800000000000000000000,
0x400000010df86f02a3a68b0284c6a000000000000000000000080000009f5c051eeb8b70b3656f75000000000000000000000100000003fb4856beadbbf894cce010000000000000000000001fffffff2dad3f550d6f18ab6096ee2000000000000000000003ffffffdde5252dd8307d5c66ffe28000000000000000000000,
0x4000000154e69a0e1279c9821dd304000000000000000000000800000021bf0de05474d1605098d4000000000000000000000100000000d810196896584cff0518e1000000000000000000001fffffffcf5f84a25a941d979485d92000000000000000000003fffffff87ca6eac1e486a6820f15b800000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,87,181⟩
def G0_root : List D4.Gram.Root := [⟨0x8000000000000000000000000000000000000000000004000000000000000000000000000000000000000000002000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000cc1bc4b01bc9a72c91f53b,0xcc1bc4b01bc9a72c91f53b0000000000000000000000040000000000000000000000000000000000000000000020000000000000000000000000000000000000000000010000000000000000000000000000000000000000000008000000000000000000000,0x2cc1bc4b01bc9a72c91f53b⟩,
⟨0x80000000000000000000000000000000000000000000040000000000000000000000000000000000000000000020000000000000000000000000000000000000000000014d5a41af952081c055f1a200000000000000000000000ae512db4f142d0d1fa4327,0xae512db4f142d0d1fa4327000000000000000000000005356906be5482070157c688000000000000000000000020000000000000000000000000000000000000000000010000000000000000000000000000000000000000000008000000000000000000000,0x2d4fe4e8cbbd311b2253bf8⟩,
⟨0x800000000000000000000000000000000000000000000400000000000000000000000000000000000000000000214b27dbfa07b1c106ce9e40000000000000000000000102dbbfbad013de3b1380b6000000000000000000000005b132b21f78ce3fcb4d9f0,0x5b132b21f78ce3fcb4d9f00000000000000000000000040b6efeeb404f78ec4e02d80000000000000000000000214b27dbfa07b1c106ce9e4000000000000000000000010000000000000000000000000000000000000000000008000000000000000000000,0x261adaa6f47b59a1e59d4c4⟩,
⟨0x80000000000000000000000000000000000000000000064fd680c5744143a2e755a800000000000000000000001adbe0bd0be1cb2eca5d24c00000000000000000000000b6b92e6397ef9adceb4af2000000000000000000000000d48b81319f0125db639f7,0xd48b81319f0125db639f7000000000000000000000002dae4b98e5fbe6b73ad2bc800000000000000000000001adbe0bd0be1cb2eca5d24c0000000000000000000000193f5a0315d1050e8b9d56a000000000000000000000008000000000000000000000,0x21e0fa251c3f734fbb23eb8⟩,
⟨0xc2e82da540419ab02aef730000000000000000000000045aa18e61ac9b2213f3ba0000000000000000000000001d5c29bb7779276b9caf66c00000000000000000000000ec0fbc790b91d3ea26c46e0000000000000000000000066ba9669d7b10ad0ad3341,0x66ba9669d7b10ad0ad3341000000000000000000000003b03ef1e42e474fa89b11b800000000000000000000001d5c29bb7779276b9caf66c0000000000000000000000116a863986b26c884fcee8000000000000000000000000c2e82da540419ab02aef73,0x2a06f7b05b1339166dcb9c6⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x8000000014347ff8e89087e34fab4da00000000000000000000ffffffffdf3108ba0c70382cf04c42000000000000000000001ffffffffea9daf552dce5e70964427800000000000000000004000000013140be6369e1556f7a526300000000000000000000,
0x7fffffffe368dd8fba642f338b876e800000000000000000001000000004ad336de389b3c233be9cf4000000000000000000020000000094508fc95ecf8c2571d4aca00000000000000000003ffffffffd53b5eaa5b9cbce12c884f00000000000000000000,
0x7fffffffa839f9844a2700f26d745580000000000000000000100000002963bc121ed1dcc3204715e0000000000000000000020000000095a66dbc7136784677d39e800000000000000000003ffffffff7cc422e831c0e0b3c1310800000000000000000000,
0x8000000170a3b2c36fd9485383f85d400000000000000000000ffffffff5073f308944e01e4dae8ab000000000000000000001ffffffff8da3763ee990bcce2e1dba00000000000000000000400000000a1a3ffc744843f1a7d5a6d00000000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,86,179⟩
def G1_root : List D4.Gram.Root := [⟨0x800000000000000000000000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000005178b375db3e951dfee914,0xa2f166ebb67d2a3bfdd22800000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x11178b375db3e951dfee914⟩,
⟨0x80000000000000000000000000000000000000000000100000000000000000000000000000000000000000000288627b8aac7be544d1467800000000000000000000003d8d57cfd365b9b5771b29,0x7b1aaf9fa6cb736aee36520000000000000000000000144313dc5563df2a268a33c00000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x10e99a74128f5365e1143f8⟩,
⟨0x800000000000000000000000000000000000000000001c0b4fd01bd8d92cdfbbf700000000000000000000000283d25999090fd353e176380000000000000000000000387d1a7f89a21abbb8485e,0x70fa34ff134435777090bc0000000000000000000000141e92ccc8487e9a9f0bb1c000000000000000000000038169fa037b1b259bf77ee000000000000000000000004000000000000000000000,0x13924a4f31a2779d9b36701⟩,
⟨0xe6b141700cfd3194cac5c000000000000000000000000dc019d7c52059994fe0818000000000000000000000019f4bef22965573e934c8f8000000000000000000000049406e1bee27e2fd55c987,0x9280dc37dc4fc5faab930e00000000000000000000000cfa5f7914b2ab9f49a647c00000000000000000000001b8033af8a40b3329fc103000000000000000000000007358a0b8067e98ca6562e0,0x12782f4175bf290aa21478c⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7fffffffbbbe1a1cafd8b675939b03700000000000000000000ffffffffbf6696d6d57fa4c2b2b1a4c00000000000000000001ffffffffc745d476af63f057044745c00000000000000000004000000012bb7556478c3fff8bbb6a540000000000000000000,
0x800000003f5864fcaea0e2dadbbb5fc0000000000000000000100000000633958ba601bb26340551f1400000000000000000020000000087f945d0d4a499243bb152100000000000000000003ffffffff8e8ba8ed5ec7e0ae088e8b80000000000000000000,
0x80000000979ddb1f3bbb1ba000b51fe80000000000000000001000000026a2a500c54492f7a51b59280000000000000000000200000000c672b174c03764c680aa3e280000000000000000003fffffffefd9a5b5b55fe930acac69300000000000000000000,
0x80000001a72acc25b09f2c7deca699000000000000000000001000000012f3bb63e77763740016a3fd0000000000000000000200000000fd6193f2ba838b6b6eed7f000000000000000000003fffffffdddf0d0e57ec5b3ac9cd81b80000000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,86,179⟩
def G2_root : List D4.Gram.Root := [⟨0x80000000000000000000000000000000000000000000100000000000000000000000000000000000000000000200000000000000000000000000000000000000000000514ff3addbfc05acdeea40,0xa29fe75bb7f80b59bdd48000000000000000000000001000000000000000000000000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x1114ff3addbfc05acdeea40⟩,
⟨0x800000000000000000000000000000000000000000001000000000000000000000000000000000000000000002790fe492413ec522f35880000000000000000000000039725492e3dac4cca50198,0x72e4a925c7b589994a0330000000000000000000000013c87f249209f629179ac4000000000000000000000002000000000000000000000000000000000000000000004000000000000000000000,0x1089451252c029d71036ca8⟩,
⟨0x800000000000000000000000000000000000000000001ac7a2c0e9e4d6e1873ba98000000000000000000000029e1c7cba757a782acf19b8000000000000000000000031130a5daddf1f7e6b9fa8,0x622614bb5bbe3efcd73f50000000000000000000000014f0e3e5d3abd3c15678cdc0000000000000000000000358f4581d3c9adc30e7753000000000000000000000004000000000000000000000,0x12ff524f8a421ca09e27185⟩,
⟨0xd7e4b3673b0dcc06b03ebc00000000000000000000001207e34078c4d9ba516b268000000000000000000000029ea0663b6c962fe66f6ad00000000000000000000000207554cf667341edc2f218,0x40eaa99ecce683db85e430000000000000000000000014f50331db64b17f337b5680000000000000000000000240fc680f189b374a2d64d000000000000000000000006bf259b39d86e603581f5e,0x1285b484c54a054d72eab6a⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x400000005d93265a73865907f2ef73d00000000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,86,175⟩
def G3_root : List D4.Gram.Root := [⟨0x66b1919e349e6f7f79fe45,0x66b1919e349e6f7f79fe45,0x66b1919e349e6f7f79fe45⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramIIEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramIIEs6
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
end D4.Seed.GramIIEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C00
noncomputable section
open B200 GramIIEs6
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
end D4.Seed.PayIIEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C20
noncomputable section
open B220 GramIIEs6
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
end D4.Seed.PayIIEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C21
noncomputable section
open B221 GramIIEs6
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
end D4.Seed.PayIIEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C30
noncomputable section
open B230 GramIIEs6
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
end D4.Seed.PayIIEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C31
noncomputable section
open B231 GramIIEs6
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
end D4.Seed.PayIIEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C32
noncomputable section
open B232 GramIIEs6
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
end D4.Seed.PayIIEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C40
noncomputable section
open B240 GramIIEs6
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
end D4.Seed.PayIIEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C41
noncomputable section
open B241 GramIIEs6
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
end D4.Seed.PayIIEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C42
noncomputable section
open B242 GramIIEs6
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
end D4.Seed.PayIIEs6C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEs6C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEs6C42
namespace D4.Quartet.Cache.IIEs6
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayIIEs6C00.positive_piece PayIIEs6C20.positive_piece) (Nonnegative.add PayIIEs6C21.positive_piece PayIIEs6C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayIIEs6C31.positive_piece PayIIEs6C32.positive_piece) (Nonnegative.add PayIIEs6C40.positive_piece (Nonnegative.add PayIIEs6C41.positive_piece PayIIEs6C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.IIEs6
