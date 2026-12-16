import SieveSpinPieces
import SieveSpinStage
import SpinLiteralMass

namespace D4.Kernel.SpinLiteral.Mass
set_option maxHeartbeats 120000000
set_option maxRecDepth 65536
set_option exponentiation.threshold 512

def word : Int := sieveSpinWord% pairWords 1134

def part0 : Dense.Piece := sieveSpinPiece% pairWords 0 128

theorem part0_ok : Dense.valid 7 (pairWords.take 128) part0 = true := by decide +kernel

def part1 : Dense.Piece := sieveSpinPiece% pairWords 128 128

theorem part1_ok : Dense.valid 7 ((pairWords.drop 128).take 128) part1 = true := by decide +kernel

def part2 : Dense.Piece := sieveSpinPiece% pairWords 256 128

theorem part2_ok : Dense.valid 7 (((pairWords.drop 128).drop 128).take 128) part2 = true := by decide +kernel

def part3 : Dense.Piece := sieveSpinPiece% pairWords 384 128

theorem part3_ok : Dense.valid 7 ((((pairWords.drop 128).drop 128).drop 128).take 128) part3 = true := by decide +kernel

def part4 : Dense.Piece := sieveSpinPiece% pairWords 512 128

theorem part4_ok : Dense.valid 7 (((((pairWords.drop 128).drop 128).drop 128).drop 128).take 128) part4 = true := by decide +kernel

def part5 : Dense.Piece := sieveSpinPiece% pairWords 640 128

theorem part5_ok : Dense.valid 7 ((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).take 128) part5 = true := by decide +kernel

def part6 : Dense.Piece := sieveSpinPiece% pairWords 768 128

theorem part6_ok : Dense.valid 7 (((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).take 128) part6 = true := by decide +kernel

def part7 : Dense.Piece := sieveSpinPiece% pairWords 896 128

theorem part7_ok : Dense.valid 7 ((((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).take 128) part7 = true := by decide +kernel

def part8 : Dense.Piece := sieveSpinPiece% pairWords 1024 110

theorem part8_ok : Dense.valid 7 ((((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).drop 128) part8 = true := by decide +kernel

theorem converted : Dense.Encodes pairWords word (2^240) :=
  Dense.finish (Dense.cut (ts:=pairWords) 128 (Dense.piece part0_ok) (
    Dense.cut (ts:=(pairWords.drop 128)) 128 (Dense.piece part1_ok) (
    Dense.cut (ts:=((pairWords.drop 128).drop 128)) 128 (Dense.piece part2_ok) (
    Dense.cut (ts:=(((pairWords.drop 128).drop 128).drop 128)) 128 (Dense.piece part3_ok) (
    Dense.cut (ts:=((((pairWords.drop 128).drop 128).drop 128).drop 128)) 128 (Dense.piece part4_ok) (
    Dense.cut (ts:=(((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128)) 128 (Dense.piece part5_ok) (
    Dense.cut (ts:=((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).drop 128)) 128 (Dense.piece part6_ok) (
    Dense.cut (ts:=(((((((pairWords.drop 128).drop 128).drop 128).drop 128).drop 128).drop 128).drop 128)) 128 (Dense.piece part7_ok) (
    Dense.piece part8_ok))))))))) (by decide +kernel) (by decide +kernel)

theorem packed (x y z u v r : ℝ) :
    Seed.Rep 256 [x,y,z,u,v,r] 16 (2^240) word (Six.eval x y z u v r pair) :=
  converted x y z u v r

#print axioms converted
#print axioms packed
end D4.Kernel.SpinLiteral.Mass
