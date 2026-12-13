import FastTree203
import FastQuadraticChunks
import FastLower203_29_30
import FastLower203_29_65

namespace A359009.FastProof203_29
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 30 [] ++ (FastLower203_29_30.dataRows ++ (FastLower203_29_65.dataRows ++ (List.replicate 101 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 203 data special 29 rows=true := by
  change (FastReducedQuadratic.checkRows s 203 data special 29 0 (List.replicate 30 [] ++ (FastLower203_29_30.dataRows ++ (FastLower203_29_65.dataRows ++ (List.replicate 101 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 203 data special 29 0 30 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 203 data special 29 30 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower203_29_30.valid,FastLower203_29_30.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 203 data special 29 65 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower203_29_65.valid,FastLower203_29_65.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 203 data special 29 102 _=true
  exact FastQuadraticChunks.empty_suffix s 203 data special 29 102 101 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<203,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 29≤a) (B : a≤29) (ab : a<b) (bc : b<c) (cn : c<203)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 203 a b) :
    special a b c=true∨CutOrSingle 203 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 203 data P (tree_support P M) data_size data_wf special rows 29 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof203_29
