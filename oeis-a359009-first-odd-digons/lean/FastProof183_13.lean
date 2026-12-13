import FastTree183
import FastQuadraticChunks
import FastLower183_13_14
import FastLower183_13_43

namespace A359009.FastProof183_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 14 [] ++ (FastLower183_13_14.dataRows ++ (FastLower183_13_43.dataRows ++ (List.replicate 91 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 183 data special 13 rows=true := by
  change (FastReducedQuadratic.checkRows s 183 data special 13 0 (List.replicate 14 [] ++ (FastLower183_13_14.dataRows ++ (FastLower183_13_43.dataRows ++ (List.replicate 91 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 183 data special 13 0 14 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 183 data special 13 14 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower183_13_14.valid,FastLower183_13_14.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 183 data special 13 43 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower183_13_43.valid,FastLower183_13_43.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 183 data special 13 92 _=true
  exact FastQuadraticChunks.empty_suffix s 183 data special 13 92 91 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<183,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (B : a≤13) (ab : a<b) (bc : b<c) (cn : c<183)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 183 a b) :
    special a b c=true∨CutOrSingle 183 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 183 data P (tree_support P M) data_size data_wf special rows 13 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof183_13
