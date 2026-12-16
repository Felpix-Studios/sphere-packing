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
import CountSeedDataUEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramUEm4
noncomputable section
def G0 : List Nat := [0x3fffffffffbabff1a6131bda89a7037e00000000000000000007ffffffffde9acf74726d6f961f9ed380000000000000000000fffffffffc35aa7f8e2cd31a94e563bc00000000000000000020000000018116ff545f6bd9d5a7fdfc00000000000000000004000000002bf087bd3ff71c3441be1860000000000000000000,
0x3fffffffff5419fb23ab4c2061a8de2000000000000000000007ffffffffba2f4bd3afe840b324109600000000000000000000fffffffffd187f5328cd6f89bf52d36800000000000000000020000000022783a209b80f4d88ffee1400000000000000000004000000003022dfea8bed7b3ab4ffbf80000000000000000000,
0x4000000000003dd3c2114d013292a4bd00000000000000000008000000000005b5018a9d98d072d6094000000000000000000100000000022acadcaf2cb99bb0a71c450000000000000000001fffffffffa30fea6519adf137ea5a6d00000000000000000003fffffffff0d6a9fe38b34c6a53958ef0000000000000000000,
0x3ffffffffffd757fc8322715ac2e992800000000000000000008000000003cdbfb80cacd1d69298faa00000000000000000001000000000000b6a03153b31a0e5ac1280000000000000000001ffffffffee8bd2f4ebfa102cc90425800000000000000000003ffffffffef4d67ba3936b7cb0fcf69c0000000000000000000,
0x400000000178a3c5bee18a331ac564ab00000000000000000007ffffffffffaeaff90644e2b585d32500000000000000000001000000000000f74f08453404ca4a92f40000000000000000001fffffffffaa0cfd91d5a61030d46f1000000000000000000003fffffffffbabff1a6131bda89a7037e0000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,83,173⟩
def G0_root : List D4.Gram.Root := [⟨0x80000000000000000000000000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000ea0f206aca13fe8b6c4fb,0xea0f206aca13fe8b6c4fb00000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x2ea0f206aca13fe8b6c4fb⟩,
⟨0x800000000000000000000000000000000000000000040000000000000000000000000000000000000000002000000000000000000000000000000000000000000180d1d3a265c9f693e32d80000000000000000000000f4305302d61f67728f850,0xf4305302d61f67728f8500000000000000000000000603474e899727da4f8cb60000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x334993cd4090462bc811bc⟩,
⟨0x8000000000000000000000000000000000000000000400000000000000000000000000000000000000000025832f65f5d256ef7df280000000000000000000000127af3196264dbbe656d6600000000000000000000005b676e0c57a01f064ff92,0x5b676e0c57a01f064ff92000000000000000000000049ebcc6589936ef995b59800000000000000000000025832f65f5d256ef7df28000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x2854bc46f421058b7732e5⟩,
⟨0x800000000000000000000000000000000000000000054ebc62a18a832b0d555c00000000000000000000001e2a74dca41d6292da0b5800000000000000000000007bec93630e02f47d90646000000000000000000000057b233a86a0feefc8a9be,0x57b233a86a0feefc8a9be00000000000000000000001efb24d8c380bd1f6419180000000000000000000001e2a74dca41d6292da0b58000000000000000000000153af18a862a0cac3555700000000000000000000000800000000000000000000,0x23829dd20b2d758e865a6f⟩,
⟨0xb71082f5a17129e72ba8c00000000000000000000002808d6d91befe0e9bf1d6000000000000000000000021136fbd3fe4a74470ac880000000000000000000000d049d4fc6153dbe9b52aa0000000000000000000000758d8ecee9e83ac531147,0x758d8ecee9e83ac53114700000000000000000000003412753f1854f6fa6d4aa800000000000000000000021136fbd3fe4a74470ac880000000000000000000000a0235b646fbf83a6fc7580000000000000000000000b71082f5a17129e72ba8c,0x2692268e9f375b186783f6⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x80000000012dbb9f57363e3e9842dd840000000000000000000ffffffffff13a86aed576b0bce3959300000000000000000001fffffffffb9547c6dc6cb63dd6c558a0000000000000000000400000000153157e3073d59d1272537b0000000000000000000,
0x7fffffffffff4c4efc5243f4778923100000000000000000000fffffffffffd4ec2199879a1c81d37830000000000000000002000000000350b34a05c9bd40b40a3a8f8000000000000000003fffffffff72a8f8db8d96c7bad8ab140000000000000000000,
0x7fffffffffffc020b3eb11fa7d05fd5600000000000000000010000000003efc40f2b6af2c7cc547bc80000000000000000001fffffffffffa9d843330f343903a6f060000000000000000003fffffffffc4ea1abb55dac2f38e564c0000000000000000000,
0x80000000028a151a6a52bc921a0f13b60000000000000000000ffffffffffff804167d623f4fa0bfaac0000000000000000001fffffffffffd313bf1490fd1de248c40000000000000000000400000000096ddcfab9b1f1f4c216ec20000000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,83,173⟩
def G1_root : List D4.Gram.Root := [⟨0x4000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000c9a82c8d316523746ed03,0x64d4164698b291ba376818000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x249a82c8d316523746ed03⟩,
⟨0x40000000000000000000000000000000000000000002000000000000000000000000000000000000000000136f231d4b18ceed1b60c40000000000000000000000614c3435a38427a350675,0x30a61a1ad1c213d1a833a800000000000000000000026de463a96319dda36c18800000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x1fcc54d1ffc4a9f0c2b6d7⟩,
⟨0x40000000000000000000000000000000000000000002f1a26b72872c4323f287c0000000000000000000000e28779987d03a0f58804c0000000000000000000000732a4da6c7022659ac5f0,0x399526d36381132cd62f800000000000000000000001c50ef330fa0741eb10098000000000000000000000178d135b943962191f943e0000000000000000000000800000000000000000000,0x220d6a54fa74f079d6d035⟩,
⟨0x593ff9dffcc6a45f43df8800000000000000000000023f4117772f7bc372c3a98000000000000000000000148d6bf66555bd48efbed00000000000000000000000a0c58e7b697f2c5400d10,0x5062c73db4bf962a006880000000000000000000000291ad7eccaab7a91df7da000000000000000000000011fa08bbb97bde1b961d4c0000000000000000000000b27ff3bff98d48be87bf1,0x2878127cc59995036b770f⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7fffffffff2dcece11a3b2fdfb3aec350000000000000000000fffffffffea830be52101c0c02fa63c00000000000000000001fffffffffd8853b10cdc34a9152ebb680000000000000000004000000000f35cf12df44955c58e56540000000000000000000,
0x80000000000040245e4c066cca3e21290000000000000000000ffffffffffff290fa094550003cc2a6400000000000000000020000000001d9cbd26e7a6a0842467b478000000000000000003fffffffffb10a76219b869522a5d76d0000000000000000000,
0x80000000002070c83a2a7d45e3b9345000000000000000000010000000002fb3bd1945df328a2d41ac00000000000000000001fffffffffffe521f4128aa00079854c80000000000000000003fffffffffaa0c2f9484070300be98f00000000000000000000,
0x80000000015eea0838c0d5db7888fdf57000000000000000001000000000040e1907454fa8bc77268a000000000000000000020000000000010091793019b328f884a40000000000000000003fffffffff96e76708d1d97efd9d761a8000000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,82,171⟩
def G2_root : List D4.Gram.Root := [⟨0x800000000000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000000000000000000000000007e668011afb35df2309b4,0xfccd00235f66bbe46136800000000000000000000010000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0x13e668011afb35df2309b4⟩,
⟨0x80000000000000000000000000000000000000000010000000000000000000000000000000000000000002b981bf83129b882b44f080000000000000000000002bc112ed183657fc01f6f,0x578225da306caff803ede00000000000000000000015cc0dfc1894dc415a27840000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0x102f14add7a89c9016a950⟩,
⟨0x8000000000000000000000000000000000000000001bb3f7655918a937a75a5c000000000000000000000164e7428b5e946a9c5099800000000000000000000029f6082349f3cb41b2f4b,0x53ec104693e7968365e960000000000000000000000b273a145af4a354e284cc0000000000000000000003767eecab231526f4eb4b8000000000000000000000400000000000000000000,0x10562ce0a1a28fd73da715⟩,
⟨0xc6a51e1428aa23c0534e60000000000000000000000bc9877faa46f2648d082c00000000000000000000014477c36e3a5e62a80b950000000000000000000000250d6db59ef72b0157eed,0x4a1adb6b3dee5602afdda0000000000000000000000a23be1b71d2f315405ca800000000000000000000017930eff548de4c91a105800000000000000000000063528f0a145511e029a73,0xe015132c23b3d2c8b7295⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x4000000000cb7e27a9543d43d36cf8138000000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,82,167⟩
def G3_root : List D4.Gram.Root := [⟨0x790f73c0b46bc225193f7,0x790f73c0b46bc225193f7,0x790f73c0b46bc225193f7⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramUEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramUEm4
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
end D4.Seed.GramUEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C00
noncomputable section
open B200 GramUEm4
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
end D4.Seed.PayUEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C20
noncomputable section
open B220 GramUEm4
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
end D4.Seed.PayUEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C21
noncomputable section
open B221 GramUEm4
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
end D4.Seed.PayUEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C30
noncomputable section
open B230 GramUEm4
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
end D4.Seed.PayUEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C31
noncomputable section
open B231 GramUEm4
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
end D4.Seed.PayUEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C32
noncomputable section
open B232 GramUEm4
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
end D4.Seed.PayUEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C40
noncomputable section
open B240 GramUEm4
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
end D4.Seed.PayUEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C41
noncomputable section
open B241 GramUEm4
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
end D4.Seed.PayUEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C42
noncomputable section
open B242 GramUEm4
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
end D4.Seed.PayUEm4C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEm4C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEm4C42
namespace D4.Quartet.Cache.UEm4
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayUEm4C00.positive_piece PayUEm4C20.positive_piece) (Nonnegative.add PayUEm4C21.positive_piece PayUEm4C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayUEm4C31.positive_piece PayUEm4C32.positive_piece) (Nonnegative.add PayUEm4C40.positive_piece (Nonnegative.add PayUEm4C41.positive_piece PayUEm4C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.UEm4
