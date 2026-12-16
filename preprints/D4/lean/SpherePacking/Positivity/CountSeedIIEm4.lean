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
import CountSeedDataIIEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramIIEm4
noncomputable section
def G0 : List Nat := [0x3fffffffffd1ffaa2f61264d987c92ced0000000000000000007ffffffffec3c6846978f259f009a6c88000000000000000000fffffffffd2934d37d274ca28e4b81fc0000000000000000002000000001063fcfdf4a29db0316fa15e0000000000000000004000000001f74e16348f20906c38b4d7c000000000000000000,
0x3fffffffff8cf5d8ec40f36d22cdcf7420000000000000000007ffffffffd5c3f5d592213c769c20a480000000000000000000fffffffffdd3292580f9f4299fac2e43000000000000000000200000000164bba344d732c6a27ac212600000000000000000040000000020c7f9fbe9453b6062df42bc000000000000000000,
0x3fffffffffffd941ef920859ff7a74cac8000000000000000007ffffffffffe980297b9874828769a8040000000000000000010000000001872d55e01b8253e564dc1e4000000000000000001fffffffffba6524b01f3e8533f585c860000000000000000003fffffffff4a4d34df49d328a392e07f0000000000000000000,
0x3ffffffffff9021517d1cf4dd493f97840000000000000000008000000002602b59cf96fbe043793f380000000000000000000fffffffffffd30052f730e9050ed35008000000000000000001fffffffff570fd7564884f1da70829200000000000000000003fffffffff61e34234bc792cf804d3644000000000000000000,
0x4000000001066bb75f9bf7c3d1f940a7a0000000000000000007ffffffffff2042a2fa39e9ba927f2f08000000000000000000ffffffffffff6507be482167fde9d32b2000000000000000001fffffffffc67aec762079b69166e7ba10000000000000000003fffffffffd1ffaa2f61264d987c92ced000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,83,173⟩
def G0_root : List D4.Gram.Root := [⟨0x80000000000000000000000000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000d9bce3432beae9b0c501c,0xd9bce3432beae9b0c501c00000000000000000000004000000000000000000000000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x2d9bce3432beae9b0c501c⟩,
⟨0x8000000000000000000000000000000000000000000400000000000000000000000000000000000000000020000000000000000000000000000000000000000001675898f21c2021ccb744c0000000000000000000000dd843ed79ce9f50c66c10,0xdd843ed79ce9f50c66c10000000000000000000000059d6263c870808732dd130000000000000000000000200000000000000000000000000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x311308b50aafa05f2c2636⟩,
⟨0x800000000000000000000000000000000000000000040000000000000000000000000000000000000000002423b078042762e981ec2800000000000000000000011f0ce8279a2a49a59581000000000000000000000005f9a8bb4b2c070f03b33f,0x5f9a8bb4b2c070f03b33f000000000000000000000047c33a09e68a92696560400000000000000000000002423b078042762e981ec2800000000000000000000010000000000000000000000000000000000000000000800000000000000000000,0x27fafc1a8907321690da51⟩,
⟨0x80000000000000000000000000000000000000000005113b512401d40d9dc7d980000000000000000000001e9af1cfbab3b9924629b8000000000000000000000094cc94b37160fd568565a000000000000000000000063cf1cf3dc7b76fe77b2f,0x63cf1cf3dc7b76fe77b2f00000000000000000000002533252cdc583f55a159680000000000000000000001e9af1cfbab3b9924629b80000000000000000000001444ed4490075036771f660000000000000000000000800000000000000000000,0x24ac898b100355da68c07d⟩,
⟨0xabc371524df89066c87f400000000000000000000002af1353c5cab7def7cc0e800000000000000000000020d26aa0d708c4901526f40000000000000000000000d67213dab6fb58ad29492000000000000000000000077cc502e33b7247198a53,0x77cc502e33b7247198a530000000000000000000000359c84f6adbed62b4a524800000000000000000000020d26aa0d708c4901526f40000000000000000000000abc4d4f172adf7bdf303a0000000000000000000000abc371524df89066c87f4,0x267f4e069f2a76f4e43e6a⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x8000000000b1ca99dd0ea030ef717eb06800000000000000000ffffffffff45593f0d47cc504de9c749c000000000000000001fffffffffdba6dcbe4f23608a1e28718c000000000000000004000000000c80e9c89b32c13d0353c260000000000000000000,
0x7fffffffffffd157d1e07c15c6bebbb78f00000000000000000fffffffffffb27ac4fb7a5ff8a549120f00000000000000000200000000019570419cd77571ea802684a000000000000000003fffffffffb74db97c9e46c1143c50e31800000000000000000,
0x7ffffffffffec29b96cf6ac4a27302f113800000000000000010000000002bec7b8681e65b741412ae1a000000000000000001fffffffffff64f589f6f4bff14a92241e000000000000000003fffffffffd1564fc351f314137a71d27000000000000000000,
0x80000000017bb4db96b92718e4daa01d6000000000000000000fffffffffffd85372d9ed58944e605e22700000000000000001ffffffffffff455f4781f0571afaeede3c0000000000000000400000000058e54cee87501877b8bf583400000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,82,171⟩
def G1_root : List D4.Gram.Root := [⟨0x8000000000000000000000000000000000000000001000000000000000000000000000000000000000000200000000000000000000000000000000000000000078939cf484ebd8c243531,0xf12739e909d7b18486a6200000000000000000000010000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0x138939cf484ebd8c243531⟩,
⟨0x800000000000000000000000000000000000000000100000000000000000000000000000000000000000029da02bd74f7a07a2541500000000000000000000002b70f85b4e43bbe34eeec,0x56e1f0b69c8777c69ddd800000000000000000000014ed015eba7bd03d12a0a80000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0xff24fdd63832fcd799716⟩,
⟨0x8000000000000000000000000000000000000000001c4bf233df8e52e5e2ff40000000000000000000000189f9f916fb44ec961fae000000000000000000000032cdbb2905d942f80f172,0x659b76520bb285f01e2e40000000000000000000000c4fcfc8b7da2764b0fd700000000000000000000003897e467bf1ca5cbc5fe80000000000000000000000400000000000000000000,0x1153cc31b637b2c225f09e⟩,
⟨0xcdd488d2a9b4f902cba280000000000000000000001398e2008dadb77139c5300000000000000000000002d14282dd82bc8bc4082100000000000000000000005923d17ef57d1f806c60c,0xb247a2fdeafa3f00d8c18000000000000000000000168a1416ec15e45e2041080000000000000000000002731c4011b5b6ee2738a6000000000000000000000066ea446954da7c8165d14,0x16899ee4631660b3f3a4ae⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7fffffffff85df31181e166b87feecf3fe00000000000000000ffffffffff2a25c30611a8fecd11d74c2000000000000000001fffffffffe850e1421969165271ef292c000000000000000004000000000970525565eca5642a64b77f000000000000000000,
0x8000000000002f9d83b0b03950e9dc3db900000000000000000fffffffffffd47dcfd051436daf8c679a000000000000000002000000000108c388612f2db3a2dc66c5f000000000000000003fffffffffd0a1c28432d22ca4e3de525800000000000000000,
0x80000000000643939b261ace0cf3af3100000000000000000010000000001edc7d82e1d7d1fec929b1e8000000000000000001fffffffffffa8fb9fa0a286db5f18cf34000000000000000003fffffffffca8970c1846a3fb34475d30800000000000000000,
0x8000000000dd70a0927d0d52ecd82a91500000000000000000100000000000c8727364c359c19e75e620000000000000000002000000000000be760ec2c0e543a770f6e400000000000000003fffffffffc2ef988c0f0b35c3ff7679ff00000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,82,171⟩
def G2_root : List D4.Gram.Root := [⟨0x800000000000000000000000000000000000000000100000000000000000000000000000000000000000020000000000000000000000000000000000000000007127f5cd477e2db4a180c,0xe24feb9a8efc5b694301800000000000000000000010000000000000000000000000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0x13127f5cd477e2db4a180c⟩,
⟨0x8000000000000000000000000000000000000000001000000000000000000000000000000000000000000288a8f9329e69eeea465e00000000000000000000003094fc27da4edda600d56,0x6129f84fb49dbb4c01aac000000000000000000000144547c994f34f775232f00000000000000000000002000000000000000000000000000000000000000000400000000000000000000,0x101aa1b4e2e1c1b8349a12⟩,
⟨0x800000000000000000000000000000000000000000195f1abef66c208c47187400000000000000000000017d416e7f43cbc53a5ce500000000000000000000002e991c5f0f1e134617213,0x5d3238be1e3c268c2e4260000000000000000000000bea0b73fa1e5e29d2e72800000000000000000000032be357decd841188e30e8000000000000000000000400000000000000000000,0x103bdb52ad1480e1e7f1fa⟩,
⟨0xb8fec5e302fde10bc50460000000000000000000000c14e976aacc06236244540000000000000000000001712eb169ea4b7db1949a00000000000000000000002c1fc029f455dde5051b5,0x583f8053e8abbbca0a36a0000000000000000000000b89758b4f525bed8ca4d00000000000000000000001829d2ed55980c46c488a80000000000000000000005c7f62f1817ef085e2823,0xe7189f235e4e56aea3421⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x40000000008122112c85a4c0e1c0dcaed400000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,82,167⟩
def G3_root : List D4.Gram.Root := [⟨0x6d7466d0e87e769d0cf68,0x6d7466d0e87e769d0cf68,0x6d7466d0e87e769d0cf68⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramIIEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramIIEm4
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
end D4.Seed.GramIIEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C00
noncomputable section
open B200 GramIIEm4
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
end D4.Seed.PayIIEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C20
noncomputable section
open B220 GramIIEm4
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
end D4.Seed.PayIIEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C21
noncomputable section
open B221 GramIIEm4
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
end D4.Seed.PayIIEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C30
noncomputable section
open B230 GramIIEm4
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
end D4.Seed.PayIIEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C31
noncomputable section
open B231 GramIIEm4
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
end D4.Seed.PayIIEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C32
noncomputable section
open B232 GramIIEm4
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
end D4.Seed.PayIIEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C40
noncomputable section
open B240 GramIIEm4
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
end D4.Seed.PayIIEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C41
noncomputable section
open B241 GramIIEm4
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
end D4.Seed.PayIIEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C42
noncomputable section
open B242 GramIIEm4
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
end D4.Seed.PayIIEm4C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayIIEm4C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramIIEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramIIEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayIIEm4C42
namespace D4.Quartet.Cache.IIEm4
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayIIEm4C00.positive_piece PayIIEm4C20.positive_piece) (Nonnegative.add PayIIEm4C21.positive_piece PayIIEm4C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayIIEm4C31.positive_piece PayIIEm4C32.positive_piece) (Nonnegative.add PayIIEm4C40.positive_piece (Nonnegative.add PayIIEm4C41.positive_piece PayIIEm4C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.IIEm4
