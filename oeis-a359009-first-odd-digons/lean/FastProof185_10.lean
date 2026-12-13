import FastTree185
import FastQuadraticChunks
import FastLower185_10_11
import FastLower185_10_38

namespace A359009.FastProof185_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices185 FastTree185
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 11 [] ++ (FastLower185_10_11.dataRows ++ (FastLower185_10_38.dataRows ++ (List.replicate 92 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 185 data special 10 rows=true := by
  change (FastReducedQuadratic.checkRows s 185 data special 10 0 (List.replicate 11 [] ++ (FastLower185_10_11.dataRows ++ (FastLower185_10_38.dataRows ++ (List.replicate 92 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 185 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 185 data special 10 11 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower185_10_11.valid,FastLower185_10_11.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 185 data special 10 38 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower185_10_38.valid,FastLower185_10_38.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 185 data special 10 93 _=true
  exact FastQuadraticChunks.empty_suffix s 185 data special 10 93 92 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<185,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<185)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 185 a b) :
    special a b c=true∨CutOrSingle 185 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 185 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof185_10
