import FastTree177
import FastQuadraticChunks
import FastLower177_8_9
import FastLower177_8_36

namespace A359009.FastProof177_8
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices177 FastTree177
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 9 [] ++ (FastLower177_8_9.dataRows ++ (FastLower177_8_36.dataRows ++ (List.replicate 88 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 177 data special 8 rows=true := by
  change (FastReducedQuadratic.checkRows s 177 data special 8 0 (List.replicate 9 [] ++ (FastLower177_8_9.dataRows ++ (FastLower177_8_36.dataRows ++ (List.replicate 88 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 177 data special 8 0 9 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 177 data special 8 9 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower177_8_9.valid,FastLower177_8_9.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 177 data special 8 36 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower177_8_36.valid,FastLower177_8_36.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 177 data special 8 89 _=true
  exact FastQuadraticChunks.empty_suffix s 177 data special 8 89 88 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<177,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 8≤a) (B : a≤8) (ab : a<b) (bc : b<c) (cn : c<177)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 177 a b) :
    special a b c=true∨CutOrSingle 177 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 177 data P (tree_support P M) data_size data_wf special rows 8 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof177_8
