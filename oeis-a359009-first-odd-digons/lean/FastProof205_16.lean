import FastTree205
import FastQuadraticChunks
import FastLower205_16_17
import FastLower205_16_43

namespace A359009.FastProof205_16
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 17 [] ++ (FastLower205_16_17.dataRows ++ (FastLower205_16_43.dataRows ++ (List.replicate 102 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 205 data special 16 rows=true := by
  change (FastReducedQuadratic.checkRows s 205 data special 16 0 (List.replicate 17 [] ++ (FastLower205_16_17.dataRows ++ (FastLower205_16_43.dataRows ++ (List.replicate 102 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 205 data special 16 0 17 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 205 data special 16 17 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_16_17.valid,FastLower205_16_17.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 16 43 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_16_43.valid,FastLower205_16_43.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 16 103 _=true
  exact FastQuadraticChunks.empty_suffix s 205 data special 16 103 102 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<205,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 16≤a) (B : a≤16) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 205 data P (tree_support P M) data_size data_wf special rows 16 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof205_16
