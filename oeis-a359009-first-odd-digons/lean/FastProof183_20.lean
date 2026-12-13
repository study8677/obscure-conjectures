import FastTree183
import FastQuadraticChunks
import FastLower183_20_21
import FastLower183_20_55

namespace A359009.FastProof183_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices183 FastTree183
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 21 [] ++ (FastLower183_20_21.dataRows ++ (FastLower183_20_55.dataRows ++ (List.replicate 91 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 183 data special 20 rows=true := by
  change (FastReducedQuadratic.checkRows s 183 data special 20 0 (List.replicate 21 [] ++ (FastLower183_20_21.dataRows ++ (FastLower183_20_55.dataRows ++ (List.replicate 91 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 183 data special 20 0 21 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 183 data special 20 21 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower183_20_21.valid,FastLower183_20_21.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 183 data special 20 55 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower183_20_55.valid,FastLower183_20_55.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 183 data special 20 92 _=true
  exact FastQuadraticChunks.empty_suffix s 183 data special 20 92 91 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<183,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<183)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 183 a b) :
    special a b c=true∨CutOrSingle 183 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 183 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof183_20
