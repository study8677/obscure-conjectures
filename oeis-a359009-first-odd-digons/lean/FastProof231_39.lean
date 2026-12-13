import FastTree231
import FastFactoredChunks
import FastLower231_39_40
import FastLower231_39_48
import FastLower231_39_62

namespace A359009.FastProof231_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 40 [] ++ (FastLower231_39_40.dataRows ++ (FastLower231_39_48.dataRows ++ (FastLower231_39_62.dataRows ++ (List.replicate 115 []))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 39 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 39 0 (List.replicate 40 [] ++ (FastLower231_39_40.dataRows ++ (FastLower231_39_48.dataRows ++ (FastLower231_39_62.dataRows ++ (List.replicate 115 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 39 0 40 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 39 40 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_39_40.valid,FastLower231_39_40.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 39 48 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_39_48.valid,FastLower231_39_48.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 39 62 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_39_62.valid,FastLower231_39_62.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 39 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 39 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_39
