import FastTree235
import FastFactoredChunks
import FastCompact235_70_71
import FastCompact235_70_83
import FastCompact235_70_95
import FastCompact235_70_107

namespace A359009.FastProof235_70
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 71 [] ++ (FastCompact235_70_71.dataRows ++ (FastCompact235_70_83.dataRows ++ (FastCompact235_70_95.dataRows ++ (FastCompact235_70_107.dataRows ++ (List.replicate 117 [])))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 70 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 70 0 (List.replicate 71 [] ++ (FastCompact235_70_71.dataRows ++ (FastCompact235_70_83.dataRows ++ (FastCompact235_70_95.dataRows ++ (FastCompact235_70_107.dataRows ++ (List.replicate 117 [])))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 70 0 71 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 70 71 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_70_71.valid,FastCompact235_70_71.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 70 83 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_70_83.valid,FastCompact235_70_83.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 70 95 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_70_95.valid,FastCompact235_70_95.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 70 107 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_70_107.valid,FastCompact235_70_107.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 70 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 70 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 70≤a) (B : a≤70) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 70 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_70
