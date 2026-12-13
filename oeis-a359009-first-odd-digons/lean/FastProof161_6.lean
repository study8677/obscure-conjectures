import FastTree161
import FastQuadraticChunks
import FastLower161_6_7
import FastLower161_6_37

namespace A359009.FastProof161_6
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices161 FastTree161
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 7 [] ++ (FastLower161_6_7.dataRows ++ (FastLower161_6_37.dataRows ++ (List.replicate 80 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 161 data special 6 rows=true := by
  change (FastReducedQuadratic.checkRows s 161 data special 6 0 (List.replicate 7 [] ++ (FastLower161_6_7.dataRows ++ (FastLower161_6_37.dataRows ++ (List.replicate 80 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 161 data special 6 0 7 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 161 data special 6 7 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower161_6_7.valid,FastLower161_6_7.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 161 data special 6 37 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower161_6_37.valid,FastLower161_6_37.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 161 data special 6 81 _=true
  exact FastQuadraticChunks.empty_suffix s 161 data special 6 81 80 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<161,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 6≤a) (B : a≤6) (ab : a<b) (bc : b<c) (cn : c<161)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 161 a b) :
    special a b c=true∨CutOrSingle 161 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 161 data P (tree_support P M) data_size data_wf special rows 6 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof161_6
