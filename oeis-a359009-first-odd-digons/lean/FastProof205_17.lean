import FastTree205
import FastQuadraticChunks
import FastLower205_17_18
import FastLower205_17_44

namespace A359009.FastProof205_17
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices205 FastTree205
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 18 [] ++ (FastLower205_17_18.dataRows ++ (FastLower205_17_44.dataRows ++ (List.replicate 102 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 205 data special 17 rows=true := by
  change (FastReducedQuadratic.checkRows s 205 data special 17 0 (List.replicate 18 [] ++ (FastLower205_17_18.dataRows ++ (FastLower205_17_44.dataRows ++ (List.replicate 102 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 205 data special 17 0 18 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 205 data special 17 18 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_17_18.valid,FastLower205_17_18.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 17 44 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower205_17_44.valid,FastLower205_17_44.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 205 data special 17 103 _=true
  exact FastQuadraticChunks.empty_suffix s 205 data special 17 103 102 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<205,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 17≤a) (B : a≤17) (ab : a<b) (bc : b<c) (cn : c<205)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 205 a b) :
    special a b c=true∨CutOrSingle 205 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 205 data P (tree_support P M) data_size data_wf special rows 17 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof205_17
