import FastTree213
import FastQuadraticChunks
import FastLower213_21_22
import FastLower213_21_49

namespace A359009.FastProof213_21
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices213 FastTree213
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 22 [] ++ (FastLower213_21_22.dataRows ++ (FastLower213_21_49.dataRows ++ (List.replicate 106 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 213 data special 21 rows=true := by
  change (FastReducedQuadratic.checkRows s 213 data special 21 0 (List.replicate 22 [] ++ (FastLower213_21_22.dataRows ++ (FastLower213_21_49.dataRows ++ (List.replicate 106 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 213 data special 21 0 22 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 213 data special 21 22 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower213_21_22.valid,FastLower213_21_22.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 213 data special 21 49 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower213_21_49.valid,FastLower213_21_49.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 213 data special 21 107 _=true
  exact FastQuadraticChunks.empty_suffix s 213 data special 21 107 106 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<213,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 21≤a) (B : a≤21) (ab : a<b) (bc : b<c) (cn : c<213)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 213 a b) :
    special a b c=true∨CutOrSingle 213 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 213 data P (tree_support P M) data_size data_wf special rows 21 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof213_21
