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
import CountSeedDataUEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramUEs6
noncomputable section
def G0 : List Nat := [0x3fffffff00ab4fa3fa299c5e1927248000000000000000000007fffffc78dbdd3a417329e05297a50000000000000000000000ffffffd4b7973e0401ecfcf93c11000000000000000000000020000006400eb758ea19b919da3d1100000000000000000000040000014b2c7c1faea03ad2806840e000000000000000000000,
0x3fffffff2b6d2020f136ab0f383ab18000000000000000000007fffffd473d5b74748960832cc8fbc000000000000000000000ffffffe5f09049d218386c80aa046000000000000000000000200000050465a71270eb81c6a630e20000000000000000000004000000c801d6eb1d4337233b47a22000000000000000000000,
0x4000000079f0b45e25e05d94efe96c6000000000000000000008000001d71cb79598c9ad41881033000000000000000000000100000016b10a32a9cc92853b776e3c000000000000000000001ffffffcbe12093a43070d9015408c0000000000000000000003ffffff52de5cf81007b3f3e4f0440000000000000000000000,
0x400000019b213f1ea52efdf5a201d24000000000000000000008000006461c2e86a89768dcd260e980000000000000000000010000003ae396f2b31935a831020660000000000000000000001ffffff51cf56dd1d225820cb323ef0000000000000000000003fffffe3c6dee9d20b994f0294bd28000000000000000000000,
0x40000001e9a0a07432607e5b3292dc8000000000000000000008000000336427e3d4a5dfbeb4403a480000000000000000000100000001e7c2d17897817653bfa5b1800000000000000000001fffffff95b69010789b55879c1d58c000000000000000000003fffffff00ab4fa3fa299c5e192724800000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,89,185⟩
def G0_root : List D4.Gram.Root := [⟨0x200000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000800000000000000000000000000000000000000000000040000000000000000000000000000000000000000000003232bbf2f75d6fffb40970a,0x3232bbf2f75d6fffb40970a00000000000000000000000100000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000020000000000000000000000,0xb232bbf2f75d6fffb40970a⟩,
⟨0x20000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000004c9c6146750195a54b1523c000000000000000000000002afd91b6196fe55572a61e3,0x2afd91b6196fe55572a61e300000000000000000000000132718519d40656952c548f0000000000000000000000008000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000020000000000000000000000,0xb14bc25953f0b0281830b01⟩,
⟨0x2000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000008203f1e7dab40b12af13154000000000000000000000004019e2ae968688d223a31cc00000000000000000000000167c80714fc195b0fddd253,0x167c80714fc195b0fddd25300000000000000000000000100678aba5a1a23488e8c730000000000000000000000008203f1e7dab40b12af1315400000000000000000000000400000000000000000000000000000000000000000000020000000000000000000000,0x970a6e4291b1dcdebb7378e⟩,
⟨0x2000000000000000000000000000000000000000000000134a48900dbb909534fcc7b00000000000000000000000080b744270c48ef74a7c615800000000000000000000000280051da556c3f2f779f5c200000000000000000000000072f9a58d576f302420cb83,0x72f9a58d576f302420cb83000000000000000000000000a001476955b0fcbdde7d7080000000000000000000000080b744270c48ef74a7c6158000000000000000000000004d29224036ee4254d3f31ec0000000000000000000000020000000000000000000000,0x81f2256fdeb66fa191c77b0⟩,
⟨0x253ce3aa880059ffee8a890000000000000000000000000fca4c23ac6ca496726077a0000000000000000000000007a8162687632a2a1cc52104000000000000000000000003ed7c4eacd2f7565f3852be000000000000000000000001f1f82ca9f362999504a391,0x1f1f82ca9f362999504a391000000000000000000000000fb5f13ab34bdd597ce14af8000000000000000000000007a8162687632a2a1cc52104000000000000000000000003f29308eb1b29259c981de800000000000000000000000253ce3aa880059ffee8a890,0xa1fd39cc04343021906ccb5⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x7fffffffda1405e039cf77bcf0eb1ea0000000000000000000100000004682dfebf65c65c0cb9827a600000000000000000001fffffffe3c2a57c47d817aaaf4a49ce000000000000000000040000000b05c7ff967640b89171311a00000000000000000000,
0x7fffffff467d77bcecfe70a4457a05000000000000000000000fffffffedc5b8b273741c30de3c2b34000000000000000000020000000620ff6bce229a054eece95a000000000000000000003fffffffc7854af88fb02f555e94939c0000000000000000000,
0x7fffffff02b7b0d57ebc34cd3b6df00000000000000000000010000000dc77b9ecd072c562dca6b80000000000000000000001fffffffdb8b7164e6e83861bc7856680000000000000000000400000011a0b7fafd97197032e609e980000000000000000000,
0x8000000cd71f772839b9fbff559714000000000000000000000fffffffe056f61aafd78699a76dbe0000000000000000000001fffffffd19f5def3b3f9c29115e814000000000000000000003fffffffed0a02f01ce7bbde78758f500000000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,88,183⟩
def G1_root : List D4.Gram.Root := [⟨0x200000000000000000000000000000000000000000000040000000000000000000000000000000000000000000008000000000000000000000000000000000000000000001351ed5375b8b2fcdf8efcf,0x26a3daa6eb7165f9bf1df9e00000000000000000000000400000000000000000000000000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000,0x4351ed5375b8b2fcdf8efcf⟩,
⟨0x200000000000000000000000000000000000000000000040000000000000000000000000000000000000000000009aafa5fea719246b7a9cfb000000000000000000000000eefd00fe056139ca749436,0x1ddfa01fc0ac27394e9286c000000000000000000000004d57d2ff538c9235bd4e7d80000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000,0x4245c4cfb539382a169ce2c⟩,
⟨0x200000000000000000000000000000000000000000000054b7063448984cddf30496800000000000000000000000829c3265b3deade6d4f56100000000000000000000000154f3dc7d037605e4675924,0x2a9e7b8fa06ec0bc8ceb24800000000000000000000000414e1932d9ef56f36a7ab0800000000000000000000000a96e0c68913099bbe6092d0000000000000000000000010000000000000000000000,0x4ad085a198d949529dd5640⟩,
⟨0x33ce6d42794c577870c4a76000000000000000000000003bd122a47a1c099f8c5dc9800000000000000000000000712fce399490932ebe4def000000000000000000000000fa49f7a77ee726696725fc,0x1f493ef4efdce4cd2ce4bf8000000000000000000000003897e71cca4849975f26f780000000000000000000000077a24548f438133f18bb930000000000000000000000019e736a13ca62bbc386253b,0x46a6188c05adb2f089b5e3b⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7ffffffaea9a915a1cbebd10c722d4000000000000000000000fffffffdd5364873bfba4d65e2ae40000000000000000000001fffffffaa6c27b40b06bb74e4988180000000000000000000040000000d917ec0d923d7d33a4999ec00000000000000000000,
0x80000005856cffd477923d12a428200000000000000000000010000000513df36c08f91588720e2860000000000000000000020000000906e5fb00aa6a2f0d922ac2000000000000000000003fffffff54d84f68160d76e9c93103000000000000000000000,
0x8000000b1627bc23184f6beab81510000000000000000000001000000173acb45c4b987f4b8ff9ae80000000000000000000020000000a27be6d811f22b10e41c50c000000000000000000003fffffff754d921cefee935978ab90000000000000000000000,
0x80000016f788e8b3702718559037a0000000000000000000001000000162c4f7846309ed7d5702a200000000000000000000020000001615b3ff51de48f44a90a080000000000000000000003ffffffd754d48ad0e5f5e8863916a000000000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,88,183⟩
def G2_root : List D4.Gram.Root := [⟨0x2000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000080000000000000000000000000000000000000000000013aefb59f629c93679a4e96,0x275df6b3ec53926cf349d2c00000000000000000000000400000000000000000000000000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000,0x43aefb59f629c93679a4e96⟩,
⟨0x2000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000098d0338712c3fefb9620e6000000000000000000000000d188f3149afe307dd128a7,0x1a311e62935fc60fba2514e000000000000000000000004c6819c38961ff7dcb107300000000000000000000000080000000000000000000000000000000000000000000010000000000000000000000,0x403295a22c0862e74fd6a73⟩,
⟨0x2000000000000000000000000000000000000000000000611b46bae030331443f775c00000000000000000000000a2c2429ae766526eaa2b39800000000000000000000000da58bdc81379307e270ff2,0x1b4b17b9026f260fc4e1fe4000000000000000000000005161214d73b3293755159cc00000000000000000000000c2368d75c060662887eeeb8000000000000000000000010000000000000000000000,0x4a44a5de96306a1ac8b443c⟩,
⟨0x28030b5ae8aadec76be94ee00000000000000000000000561c5b4185815a4eccca958000000000000000000000009f39eefd1e5def52088f5d8000000000000000000000004f5955ebc93021d62796f1,0x9eb2abd7926043ac4f2de2000000000000000000000004f9cf77e8f2ef7a90447aec00000000000000000000000ac38b6830b02b49d99952b00000000000000000000000140185ad74556f63b5f4a77,0x42656fbc361485ff0cb2a79⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x40000003158c6a21775246da7fe54a000000000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,87,177⟩
def G3_root : List D4.Gram.Root := [⟨0xf0654780ada88e321a8b99,0xf0654780ada88e321a8b99,0xf0654780ada88e321a8b99⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramUEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramUEs6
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
end D4.Seed.GramUEs6
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C00
noncomputable section
open B200 GramUEs6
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
end D4.Seed.PayUEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C20
noncomputable section
open B220 GramUEs6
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
end D4.Seed.PayUEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C21
noncomputable section
open B221 GramUEs6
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
end D4.Seed.PayUEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C30
noncomputable section
open B230 GramUEs6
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
end D4.Seed.PayUEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C31
noncomputable section
open B231 GramUEs6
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
end D4.Seed.PayUEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C32
noncomputable section
open B232 GramUEs6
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
end D4.Seed.PayUEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C40
noncomputable section
open B240 GramUEs6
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
end D4.Seed.PayUEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C41
noncomputable section
open B241 GramUEs6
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
end D4.Seed.PayUEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C42
noncomputable section
open B242 GramUEs6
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
end D4.Seed.PayUEs6C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayUEs6C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramUEs6.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramUEs6.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayUEs6C42
namespace D4.Quartet.Cache.UEs6
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayUEs6C00.positive_piece PayUEs6C20.positive_piece) (Nonnegative.add PayUEs6C21.positive_piece PayUEs6C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayUEs6C31.positive_piece PayUEs6C32.positive_piece) (Nonnegative.add PayUEs6C40.positive_piece (Nonnegative.add PayUEs6C41.positive_piece PayUEs6C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.UEs6
