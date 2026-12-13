import FastTree235
import FastFactoredChunks
import FastCompact235_50_51
import FastCompact235_50_63
import FastCompact235_50_75
import FastCompact235_50_87
import FastCompact235_50_99
import FastCompact235_50_111

namespace A359009.FastProof235_50
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 51 [] ++ (FastCompact235_50_51.dataRows ++ (FastCompact235_50_63.dataRows ++ (FastCompact235_50_75.dataRows ++ (FastCompact235_50_87.dataRows ++ (FastCompact235_50_99.dataRows ++ (FastCompact235_50_111.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 50 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 50 0 (List.replicate 51 [] ++ (FastCompact235_50_51.dataRows ++ (FastCompact235_50_63.dataRows ++ (FastCompact235_50_75.dataRows ++ (FastCompact235_50_87.dataRows ++ (FastCompact235_50_99.dataRows ++ (FastCompact235_50_111.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 50 0 51 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 50 51 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_51.valid,FastCompact235_50_51.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 63 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_63.valid,FastCompact235_50_63.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 75 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_75.valid,FastCompact235_50_75.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 87 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_87.valid,FastCompact235_50_87.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 99 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_99.valid,FastCompact235_50_99.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 111 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_50_111.valid,FastCompact235_50_111.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 50 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 50 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 50≤a) (B : a≤50) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 50 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_50
