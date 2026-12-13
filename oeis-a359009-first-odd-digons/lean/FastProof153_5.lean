import FastTree153
import FastQuadraticChunks
import FastLower153_5_6
import FastLower153_5_41

namespace A359009.FastProof153_5
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 6 [] ++ (FastLower153_5_6.dataRows ++ (FastLower153_5_41.dataRows ++ (List.replicate 76 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 153 data special 5 rows=true := by
  change (FastReducedQuadratic.checkRows s 153 data special 5 0 (List.replicate 6 [] ++ (FastLower153_5_6.dataRows ++ (FastLower153_5_41.dataRows ++ (List.replicate 76 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 153 data special 5 0 6 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 153 data special 5 6 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower153_5_6.valid,FastLower153_5_6.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 153 data special 5 41 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower153_5_41.valid,FastLower153_5_41.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 153 data special 5 77 _=true
  exact FastQuadraticChunks.empty_suffix s 153 data special 5 77 76 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<153,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 5≤a) (B : a≤5) (ab : a<b) (bc : b<c) (cn : c<153)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 153 a b) :
    special a b c=true∨CutOrSingle 153 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 153 data P (tree_support P M) data_size data_wf special rows 5 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof153_5
