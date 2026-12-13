import FastTree235
import FastFactoredChunks
import FastCompact235_45_46
import FastCompact235_45_58
import FastCompact235_45_70
import FastCompact235_45_82
import FastCompact235_45_94
import FastCompact235_45_106

namespace A359009.FastProof235_45
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 46 [] ++ (FastCompact235_45_46.dataRows ++ (FastCompact235_45_58.dataRows ++ (FastCompact235_45_70.dataRows ++ (FastCompact235_45_82.dataRows ++ (FastCompact235_45_94.dataRows ++ (FastCompact235_45_106.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 45 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 45 0 (List.replicate 46 [] ++ (FastCompact235_45_46.dataRows ++ (FastCompact235_45_58.dataRows ++ (FastCompact235_45_70.dataRows ++ (FastCompact235_45_82.dataRows ++ (FastCompact235_45_94.dataRows ++ (FastCompact235_45_106.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 45 0 46 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 45 46 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_46.valid,FastCompact235_45_46.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 58 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_58.valid,FastCompact235_45_58.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 70 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_70.valid,FastCompact235_45_70.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 82 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_82.valid,FastCompact235_45_82.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 94 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_94.valid,FastCompact235_45_94.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 106 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_45_106.valid,FastCompact235_45_106.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 45 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 45 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 45≤a) (B : a≤45) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 45 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_45
