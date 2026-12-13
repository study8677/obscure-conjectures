import FastTree155
import FastQuadraticChunks
import FastLower155_4_5
import FastLower155_4_38

namespace A359009.FastProof155_4
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 5 [] ++ (FastLower155_4_5.dataRows ++ (FastLower155_4_38.dataRows ++ (List.replicate 77 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 155 data special 4 rows=true := by
  change (FastReducedQuadratic.checkRows s 155 data special 4 0 (List.replicate 5 [] ++ (FastLower155_4_5.dataRows ++ (FastLower155_4_38.dataRows ++ (List.replicate 77 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 155 data special 4 0 5 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 155 data special 4 5 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower155_4_5.valid,FastLower155_4_5.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 155 data special 4 38 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower155_4_38.valid,FastLower155_4_38.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 155 data special 4 78 _=true
  exact FastQuadraticChunks.empty_suffix s 155 data special 4 78 77 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<155,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 4≤a) (B : a≤4) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 155 data P (tree_support P M) data_size data_wf special rows 4 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof155_4
