import FastTree235
import FastFactoredChunks
import FastCompact235_51_52
import FastCompact235_51_64
import FastCompact235_51_76
import FastCompact235_51_88
import FastCompact235_51_100
import FastCompact235_51_112

namespace A359009.FastProof235_51
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedFactored.Rows := [List.replicate 52 [] ++ (FastCompact235_51_52.dataRows ++ (FastCompact235_51_64.dataRows ++ (FastCompact235_51_76.dataRows ++ (FastCompact235_51_88.dataRows ++ (FastCompact235_51_100.dataRows ++ (FastCompact235_51_112.dataRows ++ (List.replicate 117 [])))))))]
theorem checked : FastReducedFactored.checkBlocks s 235 data special 51 rows=true := by
  change (FastReducedFactored.checkRows s 235 data special 51 0 (List.replicate 52 [] ++ (FastCompact235_51_52.dataRows ++ (FastCompact235_51_64.dataRows ++ (FastCompact235_51_76.dataRows ++ (FastCompact235_51_88.dataRows ++ (FastCompact235_51_100.dataRows ++ (FastCompact235_51_112.dataRows ++ (List.replicate 117 [])))))))) && true)=true
  rw [Bool.and_true,FastFactoredChunks.checkRows_append,FastFactoredChunks.empty_prefix s 235 data special 51 0 52 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedFactored.checkRows s 235 data special 51 52 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_52.valid,FastCompact235_51_52.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 64 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_64.valid,FastCompact235_51_64.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 76 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_76.valid,FastCompact235_51_76.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 88 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_88.valid,FastCompact235_51_88.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 100 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_100.valid,FastCompact235_51_100.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 112 _=true
  rw [FastFactoredChunks.checkRows_append,FastCompact235_51_112.valid,FastCompact235_51_112.count,Bool.true_and]
  change FastReducedFactored.checkRows s 235 data special 51 118 _=true
  exact FastFactoredChunks.empty_suffix s 235 data special 51 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 51≤a) (B : a≤51) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedFactored.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 51 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_51
