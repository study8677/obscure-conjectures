import FastTree195
import FastBoolChunks
import FastLower195_23_24
import FastLower195_23_43

namespace A359009.FastProof195_23
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 24 [] ++ (FastLower195_23_24.dataRows ++ (FastLower195_23_43.dataRows ++ (List.replicate 97 [])))]
theorem checked : FastReducedBool.checkBlocks s 195 data special 23 rows=true := by
  change (FastReducedBool.checkRows s 195 data special 23 0 (List.replicate 24 [] ++ (FastLower195_23_24.dataRows ++ (FastLower195_23_43.dataRows ++ (List.replicate 97 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 195 data special 23 0 24 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 195 data special 23 24 _=true
  rw [FastBoolChunks.checkRows_append,FastLower195_23_24.valid,FastLower195_23_24.count,Bool.true_and]
  change FastReducedBool.checkRows s 195 data special 23 43 _=true
  rw [FastBoolChunks.checkRows_append,FastLower195_23_43.valid,FastLower195_23_43.count,Bool.true_and]
  change FastReducedBool.checkRows s 195 data special 23 98 _=true
  exact FastBoolChunks.empty_suffix s 195 data special 23 98 97 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<195,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 23≤a) (B : a≤23) (ab : a<b) (bc : b<c) (cn : c<195)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 195 a b) :
    special a b c=true∨CutOrSingle 195 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 195 data P (tree_support P M) data_size data_wf special rows 23 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof195_23
