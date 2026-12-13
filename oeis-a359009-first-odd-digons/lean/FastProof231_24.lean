import FastTree231
import FastFactoredChunks
import FastLower231_24_25
import FastLower231_24_30
import FastLower231_24_39
import FastLower231_24_57

namespace A359009.FastProof231_24
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 25 [] ++ (FastLower231_24_25.dataRows ++ (FastLower231_24_30.dataRows ++ (FastLower231_24_39.dataRows ++ (FastLower231_24_57.dataRows ++ (List.replicate 115 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 24 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 24 0 (List.replicate 25 [] ++ (FastLower231_24_25.dataRows ++ (FastLower231_24_30.dataRows ++ (FastLower231_24_39.dataRows ++ (FastLower231_24_57.dataRows ++ (List.replicate 115 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 24 0 25 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 24 25 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_24_25.valid,FastLower231_24_25.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 24 30 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_24_30.valid,FastLower231_24_30.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 24 39 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_24_39.valid,FastLower231_24_39.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 24 57 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_24_57.valid,FastLower231_24_57.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 24 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 24 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 24≤a) (B : a≤24) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 24 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_24
