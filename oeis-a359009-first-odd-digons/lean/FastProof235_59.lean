import FastTree235
import FastFactoredChunks
import FastCompact235_59_60
import FastCompact235_59_72
import FastCompact235_59_84
import FastCompact235_59_96
import FastCompact235_59_108

namespace A359009.FastProof235_59
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 60 [] ++ (FastCompact235_59_60.dataRows ++ (FastCompact235_59_72.dataRows ++ (FastCompact235_59_84.dataRows ++ (FastCompact235_59_96.dataRows ++ (FastCompact235_59_108.dataRows ++ (List.replicate 117 []))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 59 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 59 0 (List.replicate 60 [] ++ (FastCompact235_59_60.dataRows ++ (FastCompact235_59_72.dataRows ++ (FastCompact235_59_84.dataRows ++ (FastCompact235_59_96.dataRows ++ (FastCompact235_59_108.dataRows ++ (List.replicate 117 []))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 59 0 60 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 59 60 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_59_60.valid,FastCompact235_59_60.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 59 72 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_59_72.valid,FastCompact235_59_72.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 59 84 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_59_84.valid,FastCompact235_59_84.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 59 96 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_59_96.valid,FastCompact235_59_96.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 59 108 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_59_108.valid,FastCompact235_59_108.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 59 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 59 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 59≤a) (B : a≤59) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 59 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_59
