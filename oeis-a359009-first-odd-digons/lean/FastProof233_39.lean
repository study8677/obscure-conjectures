import FastTree233
import FastFactoredChunks
import FastLower233_39_40
import FastLower233_39_48
import FastLower233_39_61

namespace A359009.FastProof233_39
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedFactored.Rows := [List.replicate 40 [] ++ (FastLower233_39_40.dataRows ++ (FastLower233_39_48.dataRows ++ (FastLower233_39_61.dataRows ++ (List.replicate 116 []))))]
theorem checked : FastReducedFactored.checkBlocks s 233 data special 39 rows=true := by
  change (FastReducedFactored.checkRows s 233 data special 39 0 (List.replicate 40 [] ++ (FastLower233_39_40.dataRows ++ (FastLower233_39_48.dataRows ++ (FastLower233_39_61.dataRows ++ (List.replicate 116 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 233 data special 39 0 40 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 233 data special 39 40 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_39_40.valid,FastLower233_39_40.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 39 48 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_39_48.valid,FastLower233_39_48.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 39 61 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_39_61.valid,FastLower233_39_61.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 39 117 _=true
  exact FastFactoredChunks.empty_suffix s 233 data special 39 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 39≤a) (B : a≤39) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 39 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_39
