import FastTree163
import FastQuadraticChunks
import FastLower163_7_8
import FastLower163_7_39

namespace A359009.FastProof163_7
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices163 FastTree163
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 8 [] ++ (FastLower163_7_8.dataRows ++ (FastLower163_7_39.dataRows ++ (List.replicate 81 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 163 data special 7 rows=true := by
  change (FastReducedQuadratic.checkRows s 163 data special 7 0 (List.replicate 8 [] ++ (FastLower163_7_8.dataRows ++ (FastLower163_7_39.dataRows ++ (List.replicate 81 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 163 data special 7 0 8 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 163 data special 7 8 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower163_7_8.valid,FastLower163_7_8.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 163 data special 7 39 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower163_7_39.valid,FastLower163_7_39.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 163 data special 7 82 _=true
  exact FastQuadraticChunks.empty_suffix s 163 data special 7 82 81 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<163,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 7≤a) (B : a≤7) (ab : a<b) (bc : b<c) (cn : c<163)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 163 a b) :
    special a b c=true∨CutOrSingle 163 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 163 data P (tree_support P M) data_size data_wf special rows 7 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof163_7
