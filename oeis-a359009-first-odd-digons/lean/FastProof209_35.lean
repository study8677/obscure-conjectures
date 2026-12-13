import FastTree209
import FastQuadraticChunks
import FastLower209_35_36
import FastLower209_35_78

namespace A359009.FastProof209_35
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices209 FastTree209
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 36 [] ++ (FastLower209_35_36.dataRows ++ (FastLower209_35_78.dataRows ++ (List.replicate 104 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 209 data special 35 rows=true := by
  change (FastReducedQuadratic.checkRows s 209 data special 35 0 (List.replicate 36 [] ++ (FastLower209_35_36.dataRows ++ (FastLower209_35_78.dataRows ++ (List.replicate 104 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 209 data special 35 0 36 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 209 data special 35 36 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower209_35_36.valid,FastLower209_35_36.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 209 data special 35 78 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower209_35_78.valid,FastLower209_35_78.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 209 data special 35 105 _=true
  exact FastQuadraticChunks.empty_suffix s 209 data special 35 105 104 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<209,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 35≤a) (B : a≤35) (ab : a<b) (bc : b<c) (cn : c<209)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 209 a b) :
    special a b c=true∨CutOrSingle 209 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 209 data P (tree_support P M) data_size data_wf special rows 35 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof209_35
