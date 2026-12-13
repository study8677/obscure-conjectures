import FastTree197
import FastQuadraticChunks
import FastLower197_2_3
import FastLower197_2_22

namespace A359009.FastProof197_2
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices197 FastTree197
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 3 [] ++ (FastLower197_2_3.dataRows ++ (FastLower197_2_22.dataRows ++ (List.replicate 98 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 197 data special 2 rows=true := by
  change (FastReducedQuadratic.checkRows s 197 data special 2 0 (List.replicate 3 [] ++ (FastLower197_2_3.dataRows ++ (FastLower197_2_22.dataRows ++ (List.replicate 98 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 197 data special 2 0 3 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 197 data special 2 3 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower197_2_3.valid,FastLower197_2_3.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 197 data special 2 22 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower197_2_22.valid,FastLower197_2_22.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 197 data special 2 99 _=true
  exact FastQuadraticChunks.empty_suffix s 197 data special 2 99 98 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<197,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 2≤a) (B : a≤2) (ab : a<b) (bc : b<c) (cn : c<197)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 197 a b) :
    special a b c=true∨CutOrSingle 197 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 197 data P (tree_support P M) data_size data_wf special rows 2 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof197_2
