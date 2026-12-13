import FastTree231
import FastFactoredChunks
import FastLower231_44_45
import FastLower231_44_56
import FastLower231_44_77

namespace A359009.FastProof231_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices231 FastTree231
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 45 [] ++ (FastLower231_44_45.dataRows ++ (FastLower231_44_56.dataRows ++ (FastLower231_44_77.dataRows ++ (List.replicate 115 []))))]
theorem checked : FastReducedFactored.checkBlocks s 231 data special 44 rows=true := by
  change (FastReducedFactored.checkRows s 231 data special 44 0 (List.replicate 45 [] ++ (FastLower231_44_45.dataRows ++ (FastLower231_44_56.dataRows ++ (FastLower231_44_77.dataRows ++ (List.replicate 115 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 231 data special 44 0 45 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 231 data special 44 45 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_44_45.valid,FastLower231_44_45.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 44 56 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_44_56.valid,FastLower231_44_56.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 44 77 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower231_44_77.valid,FastLower231_44_77.count,Bool.true_and]
  change FastReducedFactored.checkRows s 231 data special 44 116 _=true
  exact FastFactoredChunks.empty_suffix s 231 data special 44 116 115 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<231,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 231 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof231_44
