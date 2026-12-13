import FastTree147
import FastQuadraticChunks
import FastLower147_1_2
import FastLower147_1_70

namespace A359009.FastProof147_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 2 [] ++ (FastLower147_1_2.dataRows ++ (FastLower147_1_70.dataRows ++ (List.replicate 73 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 147 data special 1 rows=true := by
  change (FastReducedQuadratic.checkRows s 147 data special 1 0 (List.replicate 2 [] ++ (FastLower147_1_2.dataRows ++ (FastLower147_1_70.dataRows ++ (List.replicate 73 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 147 data special 1 0 2 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 147 data special 1 2 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower147_1_2.valid,FastLower147_1_2.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 147 data special 1 70 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower147_1_70.valid,FastLower147_1_70.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 147 data special 1 74 _=true
  exact FastQuadraticChunks.empty_suffix s 147 data special 1 74 73 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<147,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (B : a≤1) (ab : a<b) (bc : b<c) (cn : c<147)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 147 a b) :
    special a b c=true∨CutOrSingle 147 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 147 data P (tree_support P M) data_size data_wf special rows 1 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof147_1
