import FastTree235
import FastFactoredChunks
import FastCompact235_41_42
import FastCompact235_41_54
import FastCompact235_41_66
import FastCompact235_41_78
import FastCompact235_41_90
import FastCompact235_41_102
import FastCompact235_41_114

namespace A359009.FastProof235_41
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 42 [] ++ (FastCompact235_41_42.dataRows ++ (FastCompact235_41_54.dataRows ++ (FastCompact235_41_66.dataRows ++ (FastCompact235_41_78.dataRows ++ (FastCompact235_41_90.dataRows ++ (FastCompact235_41_102.dataRows ++ (FastCompact235_41_114.dataRows ++ (List.replicate 117 []))))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 41 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 41 0 (List.replicate 42 [] ++ (FastCompact235_41_42.dataRows ++ (FastCompact235_41_54.dataRows ++ (FastCompact235_41_66.dataRows ++ (FastCompact235_41_78.dataRows ++ (FastCompact235_41_90.dataRows ++ (FastCompact235_41_102.dataRows ++ (FastCompact235_41_114.dataRows ++ (List.replicate 117 []))))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 41 0 42 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 41 42 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_42.valid,FastCompact235_41_42.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 54 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_54.valid,FastCompact235_41_54.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 66 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_66.valid,FastCompact235_41_66.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 78 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_78.valid,FastCompact235_41_78.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 90 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_90.valid,FastCompact235_41_90.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 102 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_102.valid,FastCompact235_41_102.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 114 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_41_114.valid,FastCompact235_41_114.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 41 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 41 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 41≤a) (B : a≤41) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 41 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_41
