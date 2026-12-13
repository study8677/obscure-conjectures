import FastTree157
import FastQuadraticChunks
import FastLower157_6_7
import FastLower157_6_40

namespace A359009.FastProof157_6
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices157 FastTree157
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 7 [] ++ (FastLower157_6_7.dataRows ++ (FastLower157_6_40.dataRows ++ (List.replicate 78 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 157 data special 6 rows=true := by
  change (FastReducedQuadratic.checkRows s 157 data special 6 0 (List.replicate 7 [] ++ (FastLower157_6_7.dataRows ++ (FastLower157_6_40.dataRows ++ (List.replicate 78 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 157 data special 6 0 7 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 157 data special 6 7 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower157_6_7.valid,FastLower157_6_7.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 157 data special 6 40 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower157_6_40.valid,FastLower157_6_40.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 157 data special 6 79 _=true
  exact FastQuadraticChunks.empty_suffix s 157 data special 6 79 78 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<157,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 6≤a) (B : a≤6) (ab : a<b) (bc : b<c) (cn : c<157)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 157 a b) :
    special a b c=true∨CutOrSingle 157 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 157 data P (tree_support P M) data_size data_wf special rows 6 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof157_6
