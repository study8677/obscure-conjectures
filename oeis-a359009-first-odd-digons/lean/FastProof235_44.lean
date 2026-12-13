import FastTree235
import FastFactoredChunks
import FastCompact235_44_45
import FastCompact235_44_57
import FastCompact235_44_69
import FastCompact235_44_81
import FastCompact235_44_93
import FastCompact235_44_105
import FastCompact235_44_117

namespace A359009.FastProof235_44
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 45 [] ++ (FastCompact235_44_45.dataRows ++ (FastCompact235_44_57.dataRows ++ (FastCompact235_44_69.dataRows ++ (FastCompact235_44_81.dataRows ++ (FastCompact235_44_93.dataRows ++ (FastCompact235_44_105.dataRows ++ (FastCompact235_44_117.dataRows ++ (List.replicate 117 []))))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 44 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 44 0 (List.replicate 45 [] ++ (FastCompact235_44_45.dataRows ++ (FastCompact235_44_57.dataRows ++ (FastCompact235_44_69.dataRows ++ (FastCompact235_44_81.dataRows ++ (FastCompact235_44_93.dataRows ++ (FastCompact235_44_105.dataRows ++ (FastCompact235_44_117.dataRows ++ (List.replicate 117 []))))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 44 0 45 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 44 45 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_45.valid,FastCompact235_44_45.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 57 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_57.valid,FastCompact235_44_57.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 69 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_69.valid,FastCompact235_44_69.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 81 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_81.valid,FastCompact235_44_81.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 93 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_93.valid,FastCompact235_44_93.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 105 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_105.valid,FastCompact235_44_105.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 117 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_44_117.valid,FastCompact235_44_117.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 44 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 44 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 44≤a) (B : a≤44) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 44 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_44
