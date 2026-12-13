import FastTree211
import FastQuadraticChunks
import FastLower211_34_35
import FastLower211_34_73

namespace A359009.FastProof211_34
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices211 FastTree211
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [List.replicate 35 [] ++ (FastLower211_34_35.dataRows ++ (FastLower211_34_73.dataRows ++ (List.replicate 105 [])))]
theorem checked : FastReducedQuadratic.checkBlocks s 211 data special 34 rows=true := by
  change (FastReducedQuadratic.checkRows s 211 data special 34 0 (List.replicate 35 [] ++ (FastLower211_34_35.dataRows ++ (FastLower211_34_73.dataRows ++ (List.replicate 105 [])))) && true)=true
  rw [Bool.and_true,FastQuadraticChunks.checkRows_append,FastQuadraticChunks.empty_prefix s 211 data special 34 0 35 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedQuadratic.checkRows s 211 data special 34 35 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower211_34_35.valid,FastLower211_34_35.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 211 data special 34 73 _=true
  rw [FastQuadraticChunks.checkRows_append,FastLower211_34_73.valid,FastLower211_34_73.count,Bool.true_and]
  change FastReducedQuadratic.checkRows s 211 data special 34 106 _=true
  exact FastQuadraticChunks.empty_suffix s 211 data special 34 106 105 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<211,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 34≤a) (B : a≤34) (ab : a<b) (bc : b<c) (cn : c<211)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 211 a b) :
    special a b c=true∨CutOrSingle 211 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 211 data P (tree_support P M) data_size data_wf special rows 34 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof211_34
