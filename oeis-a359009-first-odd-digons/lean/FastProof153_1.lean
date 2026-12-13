import FastTree153
import FastQuadraticChunks
import FastLower153_1_2
import FastLower153_1_37

namespace A359009.FastProof153_1
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 2 [] ++ (FastLower153_1_2.dataRows ++ (FastLower153_1_37.dataRows ++ (List.replicate 76 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 153 data special 1 rows=true := by
  change (FastReducedQuadratic.checkRows s 153 data special 1 0 (List.replicate 2 [] ++ (FastLower153_1_2.dataRows ++ (FastLower153_1_37.dataRows ++ (List.replicate 76 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 153 data special 1 0 2 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 153 data special 1 2 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower153_1_2.valid,FastLower153_1_2.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 153 data special 1 37 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower153_1_37.valid,FastLower153_1_37.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 153 data special 1 77 _=true
  exact FastQuadraticChunks.empty_suffix s 153 data special 1 77 76 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<153,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 1≤a) (B : a≤1) (ab : a<b) (bc : b<c) (cn : c<153)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 153 a b) :
    special a b c=true∨CutOrSingle 153 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 153 data P (tree_support P M) data_size data_wf special rows 1 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof153_1
