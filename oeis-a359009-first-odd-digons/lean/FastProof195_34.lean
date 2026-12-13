import FastTree195
import FastBoolChunks
import FastLower195_34_35
import FastLower195_34_63

namespace A359009.FastProof195_34
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices195 FastTree195
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 35 [] ++ (FastLower195_34_35.dataRows ++ (FastLower195_34_63.dataRows ++ (List.replicate 97 [])))]
theorem checked : FastReducedBool.checkBlocks s 195 data special 34 rows=true := by
  change (FastReducedBool.checkRows s 195 data special 34 0 (List.replicate 35 [] ++ (FastLower195_34_35.dataRows ++ (FastLower195_34_63.dataRows ++ (List.replicate 97 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 195 data special 34 0 35 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 195 data special 34 35 _=true
  rw [FastBoolChunks.checkRows_append,FastLower195_34_35.valid,FastLower195_34_35.count,Bool.true_and]
  change FastReducedBool.checkRows s 195 data special 34 63 _=true
  rw [FastBoolChunks.checkRows_append,FastLower195_34_63.valid,FastLower195_34_63.count,Bool.true_and]
  change FastReducedBool.checkRows s 195 data special 34 98 _=true
  exact FastBoolChunks.empty_suffix s 195 data special 34 98 97 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<195,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 34≤a) (B : a≤34) (ab : a<b) (bc : b<c) (cn : c<195)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 195 a b) :
    special a b c=true∨CutOrSingle 195 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 195 data P (tree_support P M) data_size data_wf special rows 34 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof195_34
