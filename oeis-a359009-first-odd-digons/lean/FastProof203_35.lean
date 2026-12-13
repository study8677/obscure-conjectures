import FastTree203
import FastQuadraticChunks
import FastLower203_35_36
import FastLower203_35_84

namespace A359009.FastProof203_35
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices203 FastTree203
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 36 [] ++ (FastLower203_35_36.dataRows ++ (FastLower203_35_84.dataRows ++ (List.replicate 101 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 203 data special 35 rows=true := by
  change (FastReducedQuadratic.checkRows s 203 data special 35 0 (List.replicate 36 [] ++ (FastLower203_35_36.dataRows ++ (FastLower203_35_84.dataRows ++ (List.replicate 101 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 203 data special 35 0 36 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 203 data special 35 36 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower203_35_36.valid,FastLower203_35_36.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 203 data special 35 84 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower203_35_84.valid,FastLower203_35_84.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 203 data special 35 102 _=true
  exact FastQuadraticChunks.empty_suffix s 203 data special 35 102 101 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<203,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 35≤a) (B : a≤35) (ab : a<b) (bc : b<c) (cn : c<203)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 203 a b) :
    special a b c=true∨CutOrSingle 203 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 203 data P (tree_support P M) data_size data_wf special rows 35 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof203_35
