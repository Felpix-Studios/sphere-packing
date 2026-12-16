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
import CountSeedDataMassEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramMassEm4
noncomputable section
def G0 : List Nat := [0x3ffffffffe355ba8b8d98b640cd2e74000000000000000000007fffffffeef0d9da1f579aace1394b000000000000000000000ffffffff7bd68de55ff330c551ca9400000000000000000000200000000fd928cd2ca464e8780372000000000000000000000400000003c8c365314b15aac305805000000000000000000000,
0x3ffffffff5785792fa0d482c9529540000000000000000000007fffffffb503c52b9da3d591e61698000000000000000000000ffffffffcbf47c863843cd41d69342000000000000000000002000000016b1f6903f974de46e4453000000000000000000000400000001fb2519a5948c9d0f006e4000000000000000000000,
0x3ffffffffff6149b5c353d58438e7f800000000000000000000800000000005165a259c75c116d4a5000000000000000000001000000004eec22389f60483ee68faa000000000000000000001ffffffff97e8f90c70879a83ad2684000000000000000000003fffffffdef5a37957fccc315472a5000000000000000000000,
0x3ffffffffedc6cdfedf29cb09b979a0000000000000000000008000000081479faeb988aa1088ae1000000000000000000000100000000000a2cb44b38eb822da94a000000000000000000001fffffffed40f14ae768f5647985a60000000000000000000003ffffffff7786ced0fabcd56709ca5800000000000000000000,
0x4000000036248e3cb4095f7b7809d35000000000000000000007ffffffffdb8d9bfdbe53961372f34000000000000000000000ffffffffffd8526d70d4f5610e39fe000000000000000000001ffffffffabc2bc97d06a4164a94aa0000000000000000000003ffffffffe355ba8b8d98b640cd2e7400000000000000000000]

def G0_params : D4.Gram.Params := ⟨5,202,1,85,177⟩
def G0_root : List D4.Gram.Root := [⟨0x2000000000000000000000000000000000000000000010000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000003f1ffd835c9bdcc35c3ca1,0x3f1ffd835c9bdcc35c3ca1000000000000000000000010000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0xbf1ffd835c9bdcc35c3ca1⟩,
⟨0x20000000000000000000000000000000000000000000100000000000000000000000000000000000000000000800000000000000000000000000000000000000000006aee3393b6c2bcd3e619a20000000000000000000000304b389da668a4158926f2,0x304b389da668a4158926f200000000000000000000001abb8ce4edb0af34f986688000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0xc5c2526781ca027f7c33c3⟩,
⟨0x20000000000000000000000000000000000000000000100000000000000000000000000000000000000000000907ee85f06214456428c9c0000000000000000000000466376c920e177d1510d2200000000000000000000000f03ebddd40119a0c4feeb,0xf03ebddd40119a0c4feeb00000000000000000000001198ddb248385df454434880000000000000000000000907ee85f06214456428c9c0000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x9655615a25fa269efe28a3⟩,
⟨0x200000000000000000000000000000000000000000001a18ffa5ce90b34695fa12800000000000000000000008431a7c47fc9f8394b547800000000000000000000000ec3679da82acc7af7c5a800000000000000000000001b9d84c0901177c088ef3e,0x1b9d84c0901177c088ef3e000000000000000000000003b0d9e76a0ab31ebdf16a000000000000000000000008431a7c47fc9f8394b547800000000000000000000006863fe973a42cd1a57e84a00000000000000000000002000000000000000000000,0x983da1cc213ac299839b55⟩,
⟨0x3ab74f3d631d709687ee5600000000000000000000000b0cb1ab3da4d0a1d9374b000000000000000000000008660e25d10ff54fee626b0000000000000000000000031b34b423148640225d46200000000000000000000001f143b61b5cdc8dd158c74,0x1f143b61b5cdc8dd158c7400000000000000000000000c6cd2d08c521900897518800000000000000000000008660e25d10ff54fee626b000000000000000000000002c32c6acf693428764dd2c00000000000000000000003ab74f3d631d709687ee56,0xaa56cc2df118e1f81c5d3d⟩]
theorem G0_shape : G0_params.size G0 G0_root = true := by decide +kernel
theorem G0_part0 : D4.Gram.block G0_params G0 G0_root 0 4 = true := by decide +kernel
theorem G0_part4 : D4.Gram.block G0_params G0 G0_root 4 1 = true := by decide +kernel

def G1 : List Nat := [0x8000000010f38a69e7ec5c605009ac400000000000000000000fffffffffc16c330fe0f933215b355000000000000000000001ffffffffc365eb511707937fdd03b2d0000000000000000000400000000d55aa9f6d690bee459ea3100000000000000000000,
0x7ffffffffffb4bee1d37d1d78d040b400000000000000000000fffffffffee8a2a18af09f66ac5cb6000000000000000000002000000005b23f2000d64d8afec9178a00000000000000000003ffffffff86cbd6a22e0f26ffba0765a0000000000000000000,
0x7fffffffffdb08856eb440d36f28a700000000000000000000100000000908b119d5fdd6642378d3f000000000000000000001fffffffffdd1454315e13ecd58b96c000000000000000000003fffffffff05b0cc3f83e4cc856cd5400000000000000000000,
0x800000005274980b5a9b3419e485c2c00000000000000000000ffffffffffb6110add6881a6de514e000000000000000000001ffffffffffed2fb874df475e34102d00000000000000000000400000000879c534f3f62e302804d6200000000000000000000]

def G1_params : D4.Gram.Params := ⟨4,202,1,85,177⟩
def G1_root : List D4.Gram.Root := [⟨0x10000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002e9b4d42e057c9483676c5,0x174da6a1702be4a41b3b628000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x8e9b4d42e057c9483676c5⟩,
⟨0x10000000000000000000000000000000000000000000080000000000000000000000000000000000000000000554ce591e7835ea4ad63dc000000000000000000000017b3c02b910330a43f4fb7,0xbd9e015c88198521fa7db80000000000000000000000aa99cb23cf06bd495ac7b80000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x825a32f484c4dff69601a5⟩,
⟨0x100000000000000000000000000000000000000000000dff4d98158d63e99eb005000000000000000000000003d82e64e9d671a3f21b76800000000000000000000001eedd02d2ff1f8885f5ff9,0xf76e81697f8fc442faffc800000000000000000000007b05cc9d3ace347e436ed000000000000000000000006ffa6cc0ac6b1f4cf5802800000000000000000000002000000000000000000000,0x95ac79b4d4db154e6afbc1⟩,
⟨0x1b6905501344eaf4f3a3918000000000000000000000082f6a157e5388c571b7cc000000000000000000000004e7082debb7a880597312400000000000000000000002948bf9280969d3cbefc87,0x14a45fc9404b4e9e5f7e43800000000000000000000009ce105bd76f5100b2e62480000000000000000000000417b50abf29c462b8dbe60000000000000000000000036d20aa02689d5e9e74723,0xa810b3f7fe2bda3f38bb6c⟩]
theorem G1_shape : G1_params.size G1 G1_root = true := by decide +kernel
theorem G1_part0 : D4.Gram.block G1_params G1 G1_root 0 4 = true := by decide +kernel

def G2 : List Nat := [0x7ffffffff11ae52e8638cdb4d7103f000000000000000000000fffffffff0c7f327ef46d7e367ae68000000000000000000001ffffffffd9f010ffa5b5cec184017e00000000000000000000400000000a4d38ad3ba7bbce7143ade00000000000000000000,
0x80000000001c5ee8aac0b5e0693ee3e00000000000000000000ffffffffff790e88bc0fee45f56ea800000000000000000000200000000394b8320443bfafc2dda05800000000000000000003ffffffffb3e021ff4b6b9d830802fc00000000000000000000,
0x800000000232be20e2f45ef2f6d4d90000000000000000000010000000067f2373334f85348a3de1c800000000000000000001fffffffffef21d11781fdc8beadd50000000000000000000003ffffffffc31fcc9fbd1b5f8d9eb9a000000000000000000000,
0x800000002ef6371d06001428855c4c0000000000000000000010000000004657c41c5e8bde5eda9b20000000000000000000020000000000717ba2ab02d781a4fb8f800000000000000000003ffffffff88d7297431c66da6b881f800000000000000000000]

def G2_params : D4.Gram.Params := ⟨4,202,1,85,177⟩
def G2_root : List D4.Gram.Root := [⟨0x10000000000000000000000000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002cd6a608ba29d606fe2af3,0x166b53045d14eb037f15798000000000000000000000080000000000000000000000000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x8cd6a608ba29d606fe2af3⟩,
⟨0x1000000000000000000000000000000000000000000008000000000000000000000000000000000000000000051d32f29d28c8d42c9da5200000000000000000000001a1212944153eb6322b7b5,0xd09094a20a9f5b1915bda80000000000000000000000a3a65e53a5191a8593b4a40000000000000000000000400000000000000000000000000000000000000000002000000000000000000000,0x82fbaa292a9a320487a4de⟩,
⟨0x100000000000000000000000000000000000000000000ce28af63efb9fd4739b82000000000000000000000003937b7a48590959520c65800000000000000000000001b4221f5a56ecad3a93a0c,0xda110fad2b76569d49d0600000000000000000000000726f6f490b212b2a418cb00000000000000000000000671457b1f7dcfea39cdc1000000000000000000000002000000000000000000000,0x8b6829a0e42594f0080b40⟩,
⟨0x17db0d41f0e6e2dc1b013b00000000000000000000000765f85da47c63af98ed880000000000000000000000033d964e690fccace5e0506000000000000000000000016b7f36ad64d17fb829968,0xb5bf9b56b268bfdc14cb40000000000000000000000067b2c9cd21f9959cbc0a0c00000000000000000000003b2fc2ed23e31d7cc76c4000000000000000000000002fb61a83e1cdc5b8360276,0x7df2a1d8928ad1d94b5481⟩]
theorem G2_shape : G2_params.size G2 G2_root = true := by decide +kernel
theorem G2_part0 : D4.Gram.block G2_params G2 G2_root 0 4 = true := by decide +kernel

def G3 : List Nat := [0x400000001b66c0299a4e8f4d222ffe200000000000000000000]

def G3_params : D4.Gram.Params := ⟨1,202,1,85,173⟩
def G3_root : List D4.Gram.Root := [⟨0x34f0434ee675c77f26ce80,0x34f0434ee675c77f26ce80,0x34f0434ee675c77f26ce80⟩]
theorem G3_shape : G3_params.size G3 G3_root = true := by decide +kernel
theorem G3_part0 : D4.Gram.block G3_params G3 G3_root 0 1 = true := by decide +kernel

end
end D4.Seed.GramMassEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.GramMassEm4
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
end D4.Seed.GramMassEm4
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C00
noncomputable section
open B200 GramMassEm4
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
end D4.Seed.PayMassEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C20
noncomputable section
open B220 GramMassEm4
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
end D4.Seed.PayMassEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C21
noncomputable section
open B221 GramMassEm4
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
end D4.Seed.PayMassEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C30
noncomputable section
open B230 GramMassEm4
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
end D4.Seed.PayMassEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C31
noncomputable section
open B231 GramMassEm4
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
end D4.Seed.PayMassEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C32
noncomputable section
open B232 GramMassEm4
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
end D4.Seed.PayMassEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C40
noncomputable section
open B240 GramMassEm4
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
end D4.Seed.PayMassEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C41
noncomputable section
open B241 GramMassEm4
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
end D4.Seed.PayMassEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C42
noncomputable section
open B242 GramMassEm4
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
end D4.Seed.PayMassEm4C42
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C00
noncomputable section
open B200
theorem positive_piece : Nonnegative 384 4 42688301538840581013827327224557350831776625168697102611653828863975470156545471709469190526074880 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 5 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G0 5 V R) 0 5 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G0_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 5 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C00
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C20
noncomputable section
open B220
theorem positive_piece : Nonnegative 384 4 14005625375551095186801890404833809802113017706790078748305337764338739476823935139789019342176256 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C20
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C21
noncomputable section
open B221
theorem positive_piece : Nonnegative 384 4 18674167167401474200148387345881552894683268946940325171423924525822062216899688864602230406250496 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G1 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G1_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C21
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C30
noncomputable section
open B230
theorem positive_piece : Nonnegative 384 4 17156029203759555024232997639413723216330401691188011161116961657431250234815684884762994665324544 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C30
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C31
noncomputable section
open B231
theorem positive_piece : Nonnegative 384 4 21724539150859350602622209027254582970576255336555639765641930204686359920443862733688676028514304 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C31
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C32
noncomputable section
open B232
theorem positive_piece : Nonnegative 384 4 23179544081230454870270566596320803875497889600654253411226725589036140393788307014736887316217856 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 4 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G2 4 V R) 0 4 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G2_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 4 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C32
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C40
noncomputable section
open B240
theorem positive_piece : Nonnegative 384 4 300373176926377980336799927430093266116005323456404295773802726099999648937902577346979043475456 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C40
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C41
noncomputable section
open B241
theorem positive_piece : Nonnegative 384 4 278123311968868682012565753919853274614427355549926693756181050328895111493177747983868887040000 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C41
set_option maxRecDepth 32768
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 512
namespace D4.Seed.PayMassEm4C42
noncomputable section
open B242
theorem positive_piece : Nonnegative 384 4 200248784617585375529213504338751325100610949246240199445234815387674638536791478455735530029056 y0 := by
  have col : rangeOK (colOK 384 2 P0 V) 0 1 = true := C0
  have row : rangeOK (walkOK D4.Seed.GramMassEm4.G3 1 V R) 0 1 = true := L0
  rw [walkOK_eq] at row
  have h := positive_fixed (c:=bias) D4.Seed.GramMassEm4.G3_psd col row (by decide) (by decide) (by decide +kernel)
  have e : P0.fixed 384 6 2 bias 2 (rvec 1 R) = y0 := ok0
  rw [e] at h
  exact h.weaken (by decide +kernel)
#print axioms positive_piece
end
end D4.Seed.PayMassEm4C42
namespace D4.Quartet.Cache.MassEm4
open D4.Seed
theorem good : Orbit.Good repr := by
  have h := (Nonnegative.add (Nonnegative.add (Nonnegative.add PayMassEm4C00.positive_piece PayMassEm4C20.positive_piece) (Nonnegative.add PayMassEm4C21.positive_piece PayMassEm4C30.positive_piece)) (Nonnegative.add (Nonnegative.add PayMassEm4C31.positive_piece PayMassEm4C32.positive_piece) (Nonnegative.add PayMassEm4C40.positive_piece (Nonnegative.add PayMassEm4C41.positive_piece PayMassEm4C42.positive_piece))))
  exact toGood packed h (by decide +kernel) (by decide) (by decide +kernel) (by decide)
#print axioms good
end D4.Quartet.Cache.MassEm4
