import FastTree231
import FastFactoredChunks
import FastLower231_2_3
import FastLower231_2_10
import FastLower231_2_44

namespace A359009.FastProof231_2
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 3 [] ++ (FastLower231_2_3.dataRows ++ (FastLower231_2_10.dataRows ++ (FastLower231_2_44.dataRows ++ (List.replicate 115 []))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 2 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 2 0 (List.replicate 3 [] ++ (FastLower231_2_3.dataRows ++ (FastLower231_2_10.dataRows ++ (FastLower231_2_44.dataRows ++ (List.replicate 115 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 2 0 3 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 2 3 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_2_3.valid,FastLower231_2_3.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 2 10 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_2_10.valid,FastLower231_2_10.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 2 44 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_2_44.valid,FastLower231_2_44.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 2 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 2 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 2≤a) (B : a≤2) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 2 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_2
