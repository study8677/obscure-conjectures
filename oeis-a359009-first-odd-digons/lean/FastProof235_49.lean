import FastTree235
import FastFactoredChunks
import FastCompact235_49_50
import FastCompact235_49_62
import FastCompact235_49_74
import FastCompact235_49_86
import FastCompact235_49_98
import FastCompact235_49_110

namespace A359009.FastProof235_49
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 50 [] ++ (FastCompact235_49_50.dataRows ++ (FastCompact235_49_62.dataRows ++ (FastCompact235_49_74.dataRows ++ (FastCompact235_49_86.dataRows ++ (FastCompact235_49_98.dataRows ++ (FastCompact235_49_110.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 49 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 49 0 (List.replicate 50 [] ++ (FastCompact235_49_50.dataRows ++ (FastCompact235_49_62.dataRows ++ (FastCompact235_49_74.dataRows ++ (FastCompact235_49_86.dataRows ++ (FastCompact235_49_98.dataRows ++ (FastCompact235_49_110.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 49 0 50 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 49 50 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_50.valid,FastCompact235_49_50.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 62 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_62.valid,FastCompact235_49_62.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 74 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_74.valid,FastCompact235_49_74.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 86 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_86.valid,FastCompact235_49_86.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 98 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_98.valid,FastCompact235_49_98.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 110 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_49_110.valid,FastCompact235_49_110.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 49 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 49 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 49≤a) (B : a≤49) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 49 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_49
