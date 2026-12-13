import FastTree211
import FastQuadraticChunks
import FastLower211_18_19
import FastLower211_18_45

namespace A359009.FastProof211_18
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices211 FastTree211
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 19 [] ++ (FastLower211_18_19.dataRows ++ (FastLower211_18_45.dataRows ++ (List.replicate 105 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 211 data special 18 rows=true := by
  change (FastReducedQuadratic.checkRows s 211 data special 18 0 (List.replicate 19 [] ++ (FastLower211_18_19.dataRows ++ (FastLower211_18_45.dataRows ++ (List.replicate 105 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 211 data special 18 0 19 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 211 data special 18 19 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower211_18_19.valid,FastLower211_18_19.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 211 data special 18 45 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower211_18_45.valid,FastLower211_18_45.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 211 data special 18 106 _=true
  exact FastQuadraticChunks.empty_suffix s 211 data special 18 106 105 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<211,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 18≤a) (B : a≤18) (ab : a<b) (bc : b<c) (cn : c<211)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 211 a b) :
    special a b c=true∨CutOrSingle 211 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 211 data P (tree_support P M) data_size data_wf special rows 18 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof211_18
