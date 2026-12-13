import FastTree231
import FastFactoredChunks
import FastLower231_14_15
import FastLower231_14_20
import FastLower231_14_29
import FastLower231_14_49

namespace A359009.FastProof231_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 15 [] ++ (FastLower231_14_15.dataRows ++ (FastLower231_14_20.dataRows ++ (FastLower231_14_29.dataRows ++ (FastLower231_14_49.dataRows ++ (List.replicate 115 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 14 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 14 0 (List.replicate 15 [] ++ (FastLower231_14_15.dataRows ++ (FastLower231_14_20.dataRows ++ (FastLower231_14_29.dataRows ++ (FastLower231_14_49.dataRows ++ (List.replicate 115 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 14 0 15 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 14 15 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_14_15.valid,FastLower231_14_15.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 14 20 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_14_20.valid,FastLower231_14_20.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 14 29 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_14_29.valid,FastLower231_14_29.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 14 49 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_14_49.valid,FastLower231_14_49.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 14 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 14 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (B : a≤14) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 14 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_14
