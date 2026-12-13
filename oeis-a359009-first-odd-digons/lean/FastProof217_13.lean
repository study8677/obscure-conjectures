import FastTree217
import FastQuadraticChunks
import FastLower217_13_14
import FastLower217_13_36

namespace A359009.FastProof217_13
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices217 FastTree217
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 14 [] ++ (FastLower217_13_14.dataRows ++ (FastLower217_13_36.dataRows ++ (List.replicate 108 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 217 data special 13 rows=true := by
  change (FastReducedQuadratic.checkRows s 217 data special 13 0 (List.replicate 14 [] ++ (FastLower217_13_14.dataRows ++ (FastLower217_13_36.dataRows ++ (List.replicate 108 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 217 data special 13 0 14 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 217 data special 13 14 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower217_13_14.valid,FastLower217_13_14.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 217 data special 13 36 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower217_13_36.valid,FastLower217_13_36.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 217 data special 13 109 _=true
  exact FastQuadraticChunks.empty_suffix s 217 data special 13 109 108 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<217,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 13≤a) (B : a≤13) (ab : a<b) (bc : b<c) (cn : c<217)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 217 a b) :
    special a b c=true∨CutOrSingle 217 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 217 data P (tree_support P M) data_size data_wf special rows 13 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof217_13
