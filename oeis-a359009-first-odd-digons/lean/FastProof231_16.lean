import FastTree231
import FastFactoredChunks
import FastLower231_16_17
import FastLower231_16_22
import FastLower231_16_31
import FastLower231_16_50

namespace A359009.FastProof231_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 17 [] ++ (FastLower231_16_17.dataRows ++ (FastLower231_16_22.dataRows ++ (FastLower231_16_31.dataRows ++ (FastLower231_16_50.dataRows ++ (List.replicate 115 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 16 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 16 0 (List.replicate 17 [] ++ (FastLower231_16_17.dataRows ++ (FastLower231_16_22.dataRows ++ (FastLower231_16_31.dataRows ++ (FastLower231_16_50.dataRows ++ (List.replicate 115 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 16 0 17 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 16 17 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_16_17.valid,FastLower231_16_17.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 16 22 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_16_22.valid,FastLower231_16_22.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 16 31 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_16_31.valid,FastLower231_16_31.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 16 50 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_16_50.valid,FastLower231_16_50.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 16 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 16 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (B : a≤16) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 16 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_16
