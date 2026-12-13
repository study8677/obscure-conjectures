import FastTree205
import FastQuadraticChunks
import FastLower205_7_8
import FastLower205_7_29

namespace A359009.FastProof205_7
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 8 [] ++ (FastLower205_7_8.dataRows ++ (FastLower205_7_29.dataRows ++ (List.replicate 102 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 205 data special 7 rows=true := by
  change (FastReducedQuadratic.checkRows s 205 data special 7 0 (List.replicate 8 [] ++ (FastLower205_7_8.dataRows ++ (FastLower205_7_29.dataRows ++ (List.replicate 102 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 205 data special 7 0 8 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 205 data special 7 8 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_7_8.valid,FastLower205_7_8.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 7 29 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_7_29.valid,FastLower205_7_29.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 7 103 _=true
  exact FastQuadraticChunks.empty_suffix s 205 data special 7 103 102 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<205,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 7≤a) (B : a≤7) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 205 data P (tree_support P M) data_size data_wf special rows 7 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof205_7
