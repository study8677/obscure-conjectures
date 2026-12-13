import FastTree233
import FastFactoredChunks
import FastLower233_45_46
import FastLower233_45_57
import FastLower233_45_78

namespace A359009.FastProof233_45
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices233 FastTree233
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rows : List FastReducedFactored.Rows := [List.replicate 46 [] ++ (FastLower233_45_46.dataRows ++ (FastLower233_45_57.dataRows ++ (FastLower233_45_78.dataRows ++ (List.replicate 116 []))))]
theorem checked : FastReducedFactored.checkBlocks s 233 data special 45 rows=true := by
  change (FastReducedFactored.checkRows s 233 data special 45 0 (List.replicate 46 [] ++ (FastLower233_45_46.dataRows ++ (FastLower233_45_57.dataRows ++ (FastLower233_45_78.dataRows ++ (List.replicate 116 []))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 233 data special 45 0 46 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 233 data special 45 46 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_45_46.valid,FastLower233_45_46.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 45 57 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_45_57.valid,FastLower233_45_57.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 45 78 _=true
  rw [FastFactoredChunks.checkRows_append,FastLower233_45_78.valid,FastLower233_45_78.count,Bool.true_and]
  change FastReducedFactored.checkRows s 233 data special 45 117 _=true
  exact FastFactoredChunks.empty_suffix s 233 data special 45 117 116 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<233,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 45≤a) (B : a≤45) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 233 data P (tree_support P M) data_size data_wf special rows 45 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof233_45
