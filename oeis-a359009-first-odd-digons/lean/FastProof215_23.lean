import FastTree215
import FastQuadraticChunks
import FastLower215_23_24
import FastLower215_23_52

namespace A359009.FastProof215_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 24 [] ++ (FastLower215_23_24.dataRows ++ (FastLower215_23_52.dataRows ++ (List.replicate 107 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 215 data special 23 rows=true := by
  change (FastReducedQuadratic.checkRows s 215 data special 23 0 (List.replicate 24 [] ++ (FastLower215_23_24.dataRows ++ (FastLower215_23_52.dataRows ++ (List.replicate 107 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 215 data special 23 0 24 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 215 data special 23 24 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower215_23_24.valid,FastLower215_23_24.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 215 data special 23 52 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower215_23_52.valid,FastLower215_23_52.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 215 data special 23 108 _=true
  exact FastQuadraticChunks.empty_suffix s 215 data special 23 108 107 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<215,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<215)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 215 a b) :
    special a b c=true∨CutOrSingle 215 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 215 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof215_23
