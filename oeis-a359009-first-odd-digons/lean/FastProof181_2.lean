import FastTree181
import FastQuadraticChunks
import FastLower181_2_3
import FastLower181_2_25

namespace A359009.FastProof181_2
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices181 FastTree181
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 3 [] ++ (FastLower181_2_3.dataRows ++ (FastLower181_2_25.dataRows ++ (List.replicate 90 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 181 data special 2 rows=true := by
  change (FastReducedQuadratic.checkRows s 181 data special 2 0 (List.replicate 3 [] ++ (FastLower181_2_3.dataRows ++ (FastLower181_2_25.dataRows ++ (List.replicate 90 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 181 data special 2 0 3 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 181 data special 2 3 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower181_2_3.valid,FastLower181_2_3.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 181 data special 2 25 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower181_2_25.valid,FastLower181_2_25.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 181 data special 2 91 _=true
  exact FastQuadraticChunks.empty_suffix s 181 data special 2 91 90 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<181,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 2≤a) (B : a≤2) (ab : a<b) (bc : b<c) (cn : c<181)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 181 a b) :
    special a b c=true∨CutOrSingle 181 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 181 data P (tree_support P M) data_size data_wf special rows 2 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof181_2
