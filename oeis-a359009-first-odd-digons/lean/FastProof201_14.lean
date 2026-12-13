import FastTree201
import FastQuadraticChunks
import FastLower201_14_15
import FastLower201_14_41

namespace A359009.FastProof201_14
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 15 [] ++ (FastLower201_14_15.dataRows ++ (FastLower201_14_41.dataRows ++ (List.replicate 100 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 201 data special 14 rows=true := by
  change (FastReducedQuadratic.checkRows s 201 data special 14 0 (List.replicate 15 [] ++ (FastLower201_14_15.dataRows ++ (FastLower201_14_41.dataRows ++ (List.replicate 100 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 201 data special 14 0 15 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 201 data special 14 15 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower201_14_15.valid,FastLower201_14_15.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 201 data special 14 41 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower201_14_41.valid,FastLower201_14_41.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 201 data special 14 101 _=true
  exact FastQuadraticChunks.empty_suffix s 201 data special 14 101 100 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<201,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 14≤a) (B : a≤14) (ab : a<b) (bc : b<c) (cn : c<201)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 201 a b) :
    special a b c=true∨CutOrSingle 201 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 201 data P (tree_support P M) data_size data_wf special rows 14 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof201_14
