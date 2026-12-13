import FastTree169
import FastBoolChunks
import FastLower169_3_4
import FastLower169_3_20

namespace A359009.FastProof169_3
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices169 FastTree169
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [List.replicate 4 [] ++ (FastLower169_3_4.dataRows ++ (FastLower169_3_20.dataRows ++ (List.replicate 84 [])))]
theorem checked : FastReducedBool.checkBlocks s 169 data special 3 rows=true := by
  change (FastReducedBool.checkRows s 169 data special 3 0 (List.replicate 4 [] ++ (FastLower169_3_4.dataRows ++ (FastLower169_3_20.dataRows ++ (List.replicate 84 [])))) && true)=true
  rw [Bool.and_true,FastBoolChunks.checkRows_append,FastBoolChunks.empty_prefix s 169 data special 3 0 4 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedBool.checkRows s 169 data special 3 4 _=true
  rw [FastBoolChunks.checkRows_append,FastLower169_3_4.valid,FastLower169_3_4.count,Bool.true_and]
  change FastReducedBool.checkRows s 169 data special 3 20 _=true
  rw [FastBoolChunks.checkRows_append,FastLower169_3_20.valid,FastLower169_3_20.count,Bool.true_and]
  change FastReducedBool.checkRows s 169 data special 3 85 _=true
  exact FastBoolChunks.empty_suffix s 169 data special 3 85 84 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<169,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 3≤a) (B : a≤3) (ab : a<b) (bc : b<c) (cn : c<169)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 169 a b) :
    special a b c=true∨CutOrSingle 169 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 169 data P (tree_support P M) data_size data_wf special rows 3 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof169_3
