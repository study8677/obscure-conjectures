import FastTree235
import FastFactoredChunks
import FastCompact235_52_53
import FastCompact235_52_65
import FastCompact235_52_77
import FastCompact235_52_89
import FastCompact235_52_101
import FastCompact235_52_113

namespace A359009.FastProof235_52
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 53 [] ++ (FastCompact235_52_53.dataRows ++ (FastCompact235_52_65.dataRows ++ (FastCompact235_52_77.dataRows ++ (FastCompact235_52_89.dataRows ++ (FastCompact235_52_101.dataRows ++ (FastCompact235_52_113.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 52 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 52 0 (List.replicate 53 [] ++ (FastCompact235_52_53.dataRows ++ (FastCompact235_52_65.dataRows ++ (FastCompact235_52_77.dataRows ++ (FastCompact235_52_89.dataRows ++ (FastCompact235_52_101.dataRows ++ (FastCompact235_52_113.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 52 0 53 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 52 53 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_53.valid,FastCompact235_52_53.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 65 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_65.valid,FastCompact235_52_65.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 77 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_77.valid,FastCompact235_52_77.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 89 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_89.valid,FastCompact235_52_89.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 101 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_101.valid,FastCompact235_52_101.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 113 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_52_113.valid,FastCompact235_52_113.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 52 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 52 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 52≤a) (B : a≤52) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 52 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_52
