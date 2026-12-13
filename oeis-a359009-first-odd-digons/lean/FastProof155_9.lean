import FastTree155
import FastQuadraticChunks
import FastLower155_9_10
import FastLower155_9_60

namespace A359009.FastProof155_9
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 10 [] ++ (FastLower155_9_10.dataRows ++ (FastLower155_9_60.dataRows ++ (List.replicate 77 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 155 data special 9 rows=true := by
  change (FastReducedQuadratic.checkRows s 155 data special 9 0 (List.replicate 10 [] ++ (FastLower155_9_10.dataRows ++ (FastLower155_9_60.dataRows ++ (List.replicate 77 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 155 data special 9 0 10 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 155 data special 9 10 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower155_9_10.valid,FastLower155_9_10.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 155 data special 9 60 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower155_9_60.valid,FastLower155_9_60.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 155 data special 9 78 _=true
  exact FastQuadraticChunks.empty_suffix s 155 data special 9 78 77 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<155,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 9≤a) (B : a≤9) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 155 data P (tree_support P M) data_size data_wf special rows 9 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof155_9
