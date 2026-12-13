import FastTree219
import FastQuadraticChunks
import FastLower219_31_32
import FastLower219_31_64

namespace A359009.FastProof219_31
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices219 FastTree219
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 32 [] ++ (FastLower219_31_32.dataRows ++ (FastLower219_31_64.dataRows ++ (List.replicate 109 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 219 data special 31 rows=true := by
  change (FastReducedQuadratic.checkRows s 219 data special 31 0 (List.replicate 32 [] ++ (FastLower219_31_32.dataRows ++ (FastLower219_31_64.dataRows ++ (List.replicate 109 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 219 data special 31 0 32 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 219 data special 31 32 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower219_31_32.valid,FastLower219_31_32.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 219 data special 31 64 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower219_31_64.valid,FastLower219_31_64.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 219 data special 31 110 _=true
  exact FastQuadraticChunks.empty_suffix s 219 data special 31 110 109 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<219,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 31≤a) (B : a≤31) (ab : a<b) (bc : b<c) (cn : c<219)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 219 a b) :
    special a b c=true∨CutOrSingle 219 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 219 data P (tree_support P M) data_size data_wf special rows 31 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof219_31
