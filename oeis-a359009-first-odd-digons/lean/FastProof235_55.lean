import FastTree235
import FastFactoredChunks
import FastCompact235_55_56
import FastCompact235_55_68
import FastCompact235_55_80
import FastCompact235_55_92
import FastCompact235_55_104
import FastCompact235_55_116

namespace A359009.FastProof235_55
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 56 [] ++ (FastCompact235_55_56.dataRows ++ (FastCompact235_55_68.dataRows ++ (FastCompact235_55_80.dataRows ++ (FastCompact235_55_92.dataRows ++ (FastCompact235_55_104.dataRows ++ (FastCompact235_55_116.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 55 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 55 0 (List.replicate 56 [] ++ (FastCompact235_55_56.dataRows ++ (FastCompact235_55_68.dataRows ++ (FastCompact235_55_80.dataRows ++ (FastCompact235_55_92.dataRows ++ (FastCompact235_55_104.dataRows ++ (FastCompact235_55_116.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 55 0 56 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 55 56 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_56.valid,FastCompact235_55_56.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 68 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_68.valid,FastCompact235_55_68.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 80 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_80.valid,FastCompact235_55_80.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 92 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_92.valid,FastCompact235_55_92.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 104 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_104.valid,FastCompact235_55_104.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 116 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_55_116.valid,FastCompact235_55_116.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 55 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 55 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 55≤a) (B : a≤55) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 55 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_55
