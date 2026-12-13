import FastTree165
import FastFactoredChunks
import FastLower165_14_15
import FastLower165_14_23
import FastLower165_14_60

namespace A359009.FastProof165_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 15 [] ++ (FastLower165_14_15.dataRows ++ (FastLower165_14_23.dataRows ++ (FastLower165_14_60.dataRows ++ (List.replicate 82 []))))]
theorem checked : FastReducedFactored.checkBlocks s 165 data special 14 rows=true := by
  change (FastReducedFactored.checkRows s 165 data special 14 0 (List.replicate 15 [] ++ (FastLower165_14_15.dataRows ++ (FastLower165_14_23.dataRows ++ (FastLower165_14_60.dataRows ++ (List.replicate 82 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 165 data special 14 0 15 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 165 data special 14 15 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_14_15.valid,FastLower165_14_15.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 14 23 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_14_23.valid,FastLower165_14_23.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 14 60 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_14_60.valid,FastLower165_14_60.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 14 83 _=true
  exact FastFactoredChunks.empty_suffix s 165 data special 14 83 82 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<165,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (B : a≤14) (ab : a<b) (bc : b<c) (cn : c<165)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 165 a b) :
    special a b c=true∨CutOrSingle 165 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 165 data P (tree_support P M) data_size data_wf special rows 14 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof165_14
