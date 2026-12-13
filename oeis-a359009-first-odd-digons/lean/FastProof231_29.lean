import FastTree231
import FastFactoredChunks
import FastLower231_29_30
import FastLower231_29_36
import FastLower231_29_46
import FastLower231_29_70

namespace A359009.FastProof231_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 30 [] ++ (FastLower231_29_30.dataRows ++ (FastLower231_29_36.dataRows ++ (FastLower231_29_46.dataRows ++ (FastLower231_29_70.dataRows ++ (List.replicate 115 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 29 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 29 0 (List.replicate 30 [] ++ (FastLower231_29_30.dataRows ++ (FastLower231_29_36.dataRows ++ (FastLower231_29_46.dataRows ++ (FastLower231_29_70.dataRows ++ (List.replicate 115 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 29 0 30 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 29 30 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_29_30.valid,FastLower231_29_30.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 29 36 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_29_36.valid,FastLower231_29_36.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 29 46 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_29_46.valid,FastLower231_29_46.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 29 70 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_29_70.valid,FastLower231_29_70.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 29 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 29 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_29
