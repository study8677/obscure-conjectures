import FastTree235
import FastFactoredChunks
import FastCompact235_46_47
import FastCompact235_46_59
import FastCompact235_46_71
import FastCompact235_46_83
import FastCompact235_46_95
import FastCompact235_46_107

namespace A359009.FastProof235_46
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 47 [] ++ (FastCompact235_46_47.dataRows ++ (FastCompact235_46_59.dataRows ++ (FastCompact235_46_71.dataRows ++ (FastCompact235_46_83.dataRows ++ (FastCompact235_46_95.dataRows ++ (FastCompact235_46_107.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 46 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 46 0 (List.replicate 47 [] ++ (FastCompact235_46_47.dataRows ++ (FastCompact235_46_59.dataRows ++ (FastCompact235_46_71.dataRows ++ (FastCompact235_46_83.dataRows ++ (FastCompact235_46_95.dataRows ++ (FastCompact235_46_107.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 46 0 47 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 46 47 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_47.valid,FastCompact235_46_47.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 59 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_59.valid,FastCompact235_46_59.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 71 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_71.valid,FastCompact235_46_71.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 83 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_83.valid,FastCompact235_46_83.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 95 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_95.valid,FastCompact235_46_95.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 107 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_46_107.valid,FastCompact235_46_107.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 46 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 46 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 46≤a) (B : a≤46) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 46 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_46
