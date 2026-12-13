import FastTree233
import FastFactoredChunks
import FastLower233_10_11
import FastLower233_10_16
import FastLower233_10_27
import FastLower233_10_53

namespace A359009.FastProof233_10
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedFactored.Rows := [List.replicate 11 [] ++ (FastLower233_10_11.dataRows ++ (FastLower233_10_16.dataRows ++ (FastLower233_10_27.dataRows ++ (FastLower233_10_53.dataRows ++ (List.replicate 116 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 233 data special 10 rows=true := by
  change (FastReducedFactored.checkRows s 233 data special 10 0 (List.replicate 11 [] ++ (FastLower233_10_11.dataRows ++ (FastLower233_10_16.dataRows ++ (FastLower233_10_27.dataRows ++ (FastLower233_10_53.dataRows ++ (List.replicate 116 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 233 data special 10 0 11 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 233 data special 10 11 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_10_11.valid,FastLower233_10_11.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 10 16 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_10_16.valid,FastLower233_10_16.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 10 27 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_10_27.valid,FastLower233_10_27.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 10 53 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_10_53.valid,FastLower233_10_53.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 10 117 _=true
  exact FastFactoredChunks.empty_suffix s 233 data special 10 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 10≤a) (B : a≤10) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 10 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_10
