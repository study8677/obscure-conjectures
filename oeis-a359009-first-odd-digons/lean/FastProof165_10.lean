import FastTree165
import FastFactoredChunks
import FastLower165_10_11
import FastLower165_10_19
import FastLower165_10_69

namespace A359009.FastProof165_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 11 [] ++ (FastLower165_10_11.dataRows ++ (FastLower165_10_19.dataRows ++ (FastLower165_10_69.dataRows ++ (List.replicate 82 []))))]
theorem checked : FastReducedFactored.checkBlocks s 165 data special 10 rows=true := by
  change (FastReducedFactored.checkRows s 165 data special 10 0 (List.replicate 11 [] ++ (FastLower165_10_11.dataRows ++ (FastLower165_10_19.dataRows ++ (FastLower165_10_69.dataRows ++ (List.replicate 82 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 165 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 165 data special 10 11 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_10_11.valid,FastLower165_10_11.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 10 19 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_10_19.valid,FastLower165_10_19.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 10 69 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_10_69.valid,FastLower165_10_69.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 10 83 _=true
  exact FastFactoredChunks.empty_suffix s 165 data special 10 83 82 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<165,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<165)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 165 a b) :
    special a b c=true∨CutOrSingle 165 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 165 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof165_10
