import FastTree187
import FastQuadraticChunks
import FastLower187_26_27
import FastLower187_26_67

namespace A359009.FastProof187_26
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices187 FastTree187
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 27 [] ++ (FastLower187_26_27.dataRows ++ (FastLower187_26_67.dataRows ++ (List.replicate 93 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 187 data special 26 rows=true := by
  change (FastReducedQuadratic.checkRows s 187 data special 26 0 (List.replicate 27 [] ++ (FastLower187_26_27.dataRows ++ (FastLower187_26_67.dataRows ++ (List.replicate 93 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 187 data special 26 0 27 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 187 data special 26 27 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower187_26_27.valid,FastLower187_26_27.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 187 data special 26 67 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower187_26_67.valid,FastLower187_26_67.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 187 data special 26 94 _=true
  exact FastQuadraticChunks.empty_suffix s 187 data special 26 94 93 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<187,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 26≤a) (B : a≤26) (ab : a<b) (bc : b<c) (cn : c<187)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 187 a b) :
    special a b c=true∨CutOrSingle 187 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 187 data P (tree_support P M) data_size data_wf special rows 26 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof187_26
