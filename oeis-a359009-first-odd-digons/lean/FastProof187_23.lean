import FastTree187
import FastQuadraticChunks
import FastLower187_23_24
import FastLower187_23_59

namespace A359009.FastProof187_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices187 FastTree187
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 24 [] ++ (FastLower187_23_24.dataRows ++ (FastLower187_23_59.dataRows ++ (List.replicate 93 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 187 data special 23 rows=true := by
  change (FastReducedQuadratic.checkRows s 187 data special 23 0 (List.replicate 24 [] ++ (FastLower187_23_24.dataRows ++ (FastLower187_23_59.dataRows ++ (List.replicate 93 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 187 data special 23 0 24 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 187 data special 23 24 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower187_23_24.valid,FastLower187_23_24.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 187 data special 23 59 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower187_23_59.valid,FastLower187_23_59.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 187 data special 23 94 _=true
  exact FastQuadraticChunks.empty_suffix s 187 data special 23 94 93 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<187,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<187)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 187 a b) :
    special a b c=true∨CutOrSingle 187 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 187 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof187_23
