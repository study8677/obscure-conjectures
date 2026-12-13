import FastTree201
import FastQuadraticChunks
import FastLower201_31_32
import FastLower201_31_72

namespace A359009.FastProof201_31
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices201 FastTree201
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 32 [] ++ (FastLower201_31_32.dataRows ++ (FastLower201_31_72.dataRows ++ (List.replicate 100 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 201 data special 31 rows=true := by
  change (FastReducedQuadratic.checkRows s 201 data special 31 0 (List.replicate 32 [] ++ (FastLower201_31_32.dataRows ++ (FastLower201_31_72.dataRows ++ (List.replicate 100 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 201 data special 31 0 32 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 201 data special 31 32 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower201_31_32.valid,FastLower201_31_32.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 201 data special 31 72 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower201_31_72.valid,FastLower201_31_72.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 201 data special 31 101 _=true
  exact FastQuadraticChunks.empty_suffix s 201 data special 31 101 100 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<201,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 31≤a) (B : a≤31) (ab : a<b) (bc : b<c) (cn : c<201)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 201 a b) :
    special a b c=true∨CutOrSingle 201 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 201 data P (tree_support P M) data_size data_wf special rows 31 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof201_31
