import FastTree165
import FastFactoredChunks
import FastLower165_15_16
import FastLower165_15_24
import FastLower165_15_59

namespace A359009.FastProof165_15
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 16 [] ++ (FastLower165_15_16.dataRows ++ (FastLower165_15_24.dataRows ++ (FastLower165_15_59.dataRows ++ (List.replicate 82 []))))]
theorem checked : FastReducedFactored.checkBlocks s 165 data special 15 rows=true := by
  change (FastReducedFactored.checkRows s 165 data special 15 0 (List.replicate 16 [] ++ (FastLower165_15_16.dataRows ++ (FastLower165_15_24.dataRows ++ (FastLower165_15_59.dataRows ++ (List.replicate 82 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 165 data special 15 0 16 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 165 data special 15 16 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_15_16.valid,FastLower165_15_16.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 15 24 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_15_24.valid,FastLower165_15_24.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 15 59 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_15_59.valid,FastLower165_15_59.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 15 83 _=true
  exact FastFactoredChunks.empty_suffix s 165 data special 15 83 82 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<165,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 15≤a) (B : a≤15) (ab : a<b) (bc : b<c) (cn : c<165)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 165 a b) :
    special a b c=true∨CutOrSingle 165 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 165 data P (tree_support P M) data_size data_wf special rows 15 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof165_15
