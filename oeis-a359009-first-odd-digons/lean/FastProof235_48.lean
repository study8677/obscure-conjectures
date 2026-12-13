import FastTree235
import FastFactoredChunks
import FastCompact235_48_49
import FastCompact235_48_61
import FastCompact235_48_73
import FastCompact235_48_85
import FastCompact235_48_97
import FastCompact235_48_109

namespace A359009.FastProof235_48
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 49 [] ++ (FastCompact235_48_49.dataRows ++ (FastCompact235_48_61.dataRows ++ (FastCompact235_48_73.dataRows ++ (FastCompact235_48_85.dataRows ++ (FastCompact235_48_97.dataRows ++ (FastCompact235_48_109.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 48 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 48 0 (List.replicate 49 [] ++ (FastCompact235_48_49.dataRows ++ (FastCompact235_48_61.dataRows ++ (FastCompact235_48_73.dataRows ++ (FastCompact235_48_85.dataRows ++ (FastCompact235_48_97.dataRows ++ (FastCompact235_48_109.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 48 0 49 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 48 49 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_49.valid,FastCompact235_48_49.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 61 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_61.valid,FastCompact235_48_61.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 73 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_73.valid,FastCompact235_48_73.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 85 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_85.valid,FastCompact235_48_85.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 97 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_97.valid,FastCompact235_48_97.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 109 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_48_109.valid,FastCompact235_48_109.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 48 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 48 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 48≤a) (B : a≤48) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 48 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_48
