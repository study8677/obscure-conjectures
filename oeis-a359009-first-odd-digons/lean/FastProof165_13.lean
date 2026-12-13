import FastTree165
import FastFactoredChunks
import FastLower165_13_14
import FastLower165_13_22
import FastLower165_13_55

namespace A359009.FastProof165_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices165 FastTree165
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 14 [] ++ (FastLower165_13_14.dataRows ++ (FastLower165_13_22.dataRows ++ (FastLower165_13_55.dataRows ++ (List.replicate 82 []))))]
theorem checked : FastReducedFactored.checkBlocks s 165 data special 13 rows=true := by
  change (FastReducedFactored.checkRows s 165 data special 13 0 (List.replicate 14 [] ++ (FastLower165_13_14.dataRows ++ (FastLower165_13_22.dataRows ++ (FastLower165_13_55.dataRows ++ (List.replicate 82 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 165 data special 13 0 14 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 165 data special 13 14 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_13_14.valid,FastLower165_13_14.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 13 22 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_13_22.valid,FastLower165_13_22.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 13 55 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower165_13_55.valid,FastLower165_13_55.count,Bool.true_and]
  change FastReducedFactored.checkRows s 165 data special 13 83 _=true
  exact FastFactoredChunks.empty_suffix s 165 data special 13 83 82 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<165,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (B : a≤13) (ab : a<b) (bc : b<c) (cn : c<165)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 165 a b) :
    special a b c=true∨CutOrSingle 165 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 165 data P (tree_support P M) data_size data_wf special rows 13 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof165_13
