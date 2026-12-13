import FastTree159
import FastQuadraticChunks
import FastLower159_8_9
import FastLower159_8_44

namespace A359009.FastProof159_8
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices159 FastTree159
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 9 [] ++ (FastLower159_8_9.dataRows ++ (FastLower159_8_44.dataRows ++ (List.replicate 79 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 159 data special 8 rows=true := by
  change (FastReducedQuadratic.checkRows s 159 data special 8 0 (List.replicate 9 [] ++ (FastLower159_8_9.dataRows ++ (FastLower159_8_44.dataRows ++ (List.replicate 79 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 159 data special 8 0 9 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 159 data special 8 9 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower159_8_9.valid,FastLower159_8_9.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 159 data special 8 44 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower159_8_44.valid,FastLower159_8_44.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 159 data special 8 80 _=true
  exact FastQuadraticChunks.empty_suffix s 159 data special 8 80 79 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<159,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 8≤a) (B : a≤8) (ab : a<b) (bc : b<c) (cn : c<159)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 159 a b) :
    special a b c=true∨CutOrSingle 159 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 159 data P (tree_support P M) data_size data_wf special rows 8 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof159_8
