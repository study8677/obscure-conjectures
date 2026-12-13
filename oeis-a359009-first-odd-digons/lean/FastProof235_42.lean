import FastTree235
import FastFactoredChunks
import FastCompact235_42_43
import FastCompact235_42_55
import FastCompact235_42_67
import FastCompact235_42_79
import FastCompact235_42_91
import FastCompact235_42_103
import FastCompact235_42_115

namespace A359009.FastProof235_42
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 43 [] ++ (FastCompact235_42_43.dataRows ++ (FastCompact235_42_55.dataRows ++ (FastCompact235_42_67.dataRows ++ (FastCompact235_42_79.dataRows ++ (FastCompact235_42_91.dataRows ++ (FastCompact235_42_103.dataRows ++ (FastCompact235_42_115.dataRows ++ (List.replicate 117 []))))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 42 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 42 0 (List.replicate 43 [] ++ (FastCompact235_42_43.dataRows ++ (FastCompact235_42_55.dataRows ++ (FastCompact235_42_67.dataRows ++ (FastCompact235_42_79.dataRows ++ (FastCompact235_42_91.dataRows ++ (FastCompact235_42_103.dataRows ++ (FastCompact235_42_115.dataRows ++ (List.replicate 117 []))))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 42 0 43 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 42 43 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_43.valid,FastCompact235_42_43.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 55 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_55.valid,FastCompact235_42_55.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 67 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_67.valid,FastCompact235_42_67.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 79 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_79.valid,FastCompact235_42_79.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 91 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_91.valid,FastCompact235_42_91.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 103 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_103.valid,FastCompact235_42_103.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 115 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_42_115.valid,FastCompact235_42_115.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 42 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 42 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 42≤a) (B : a≤42) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 42 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_42
