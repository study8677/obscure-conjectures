import FastTree231
import FastFactoredChunks
import FastLower231_12_13
import FastLower231_12_18
import FastLower231_12_28
import FastLower231_12_50

namespace A359009.FastProof231_12
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 13 [] ++ (FastLower231_12_13.dataRows ++ (FastLower231_12_18.dataRows ++ (FastLower231_12_28.dataRows ++ (FastLower231_12_50.dataRows ++ (List.replicate 115 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 12 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 12 0 (List.replicate 13 [] ++ (FastLower231_12_13.dataRows ++ (FastLower231_12_18.dataRows ++ (FastLower231_12_28.dataRows ++ (FastLower231_12_50.dataRows ++ (List.replicate 115 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 12 0 13 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 12 13 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_12_13.valid,FastLower231_12_13.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 12 18 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_12_18.valid,FastLower231_12_18.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 12 28 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_12_28.valid,FastLower231_12_28.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 12 50 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_12_50.valid,FastLower231_12_50.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 12 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 12 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 12≤a) (B : a≤12) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 12 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_12
