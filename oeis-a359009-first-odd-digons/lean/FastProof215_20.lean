import FastTree215
import FastQuadraticChunks
import FastLower215_20_21
import FastLower215_20_47

namespace A359009.FastProof215_20
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices215 FastTree215
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 21 [] ++ (FastLower215_20_21.dataRows ++ (FastLower215_20_47.dataRows ++ (List.replicate 107 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 215 data special 20 rows=true := by
  change (FastReducedQuadratic.checkRows s 215 data special 20 0 (List.replicate 21 [] ++ (FastLower215_20_21.dataRows ++ (FastLower215_20_47.dataRows ++ (List.replicate 107 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 215 data special 20 0 21 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 215 data special 20 21 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower215_20_21.valid,FastLower215_20_21.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 215 data special 20 47 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower215_20_47.valid,FastLower215_20_47.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 215 data special 20 108 _=true
  exact FastQuadraticChunks.empty_suffix s 215 data special 20 108 107 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<215,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 20≤a) (B : a≤20) (ab : a<b) (bc : b<c) (cn : c<215)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 215 a b) :
    special a b c=true∨CutOrSingle 215 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 215 data P (tree_support P M) data_size data_wf special rows 20 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof215_20
