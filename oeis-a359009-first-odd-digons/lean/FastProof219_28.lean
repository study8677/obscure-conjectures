import FastTree219
import FastQuadraticChunks
import FastLower219_28_29
import FastLower219_28_58

namespace A359009.FastProof219_28
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 29 [] ++ (FastLower219_28_29.dataRows ++ (FastLower219_28_58.dataRows ++ (List.replicate 109 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 219 data special 28 rows=true := by
  change (FastReducedQuadratic.checkRows s 219 data special 28 0 (List.replicate 29 [] ++ (FastLower219_28_29.dataRows ++ (FastLower219_28_58.dataRows ++ (List.replicate 109 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 219 data special 28 0 29 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 219 data special 28 29 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower219_28_29.valid,FastLower219_28_29.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 219 data special 28 58 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower219_28_58.valid,FastLower219_28_58.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 219 data special 28 110 _=true
  exact FastQuadraticChunks.empty_suffix s 219 data special 28 110 109 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<219,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 28≤a) (B : a≤28) (ab : a<b) (bc : b<c) (cn : c<219)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 219 a b) :
    special a b c=true∨CutOrSingle 219 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 219 data P (tree_support P M) data_size data_wf special rows 28 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof219_28
