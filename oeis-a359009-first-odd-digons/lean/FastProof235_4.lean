import FastTree235
import FastSignedChunks
import FastCompact235_4_5
import FastCompact235_4_17
import FastCompact235_4_29
import FastCompact235_4_41
import FastCompact235_4_53
import FastCompact235_4_65
import FastCompact235_4_77
import FastCompact235_4_89
import FastCompact235_4_101
import FastCompact235_4_113

namespace A359009.FastProof235_4
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 5 [] ++ (FastCompact235_4_5.dataRows ++ (FastCompact235_4_17.dataRows ++ (FastCompact235_4_29.dataRows ++ (FastCompact235_4_41.dataRows ++ (FastCompact235_4_53.dataRows ++ (FastCompact235_4_65.dataRows ++ (FastCompact235_4_77.dataRows ++ (FastCompact235_4_89.dataRows ++ (FastCompact235_4_101.dataRows ++ (FastCompact235_4_113.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 4 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 4 0 (List.replicate 5 [] ++ (FastCompact235_4_5.dataRows ++ (FastCompact235_4_17.dataRows ++ (FastCompact235_4_29.dataRows ++ (FastCompact235_4_41.dataRows ++ (FastCompact235_4_53.dataRows ++ (FastCompact235_4_65.dataRows ++ (FastCompact235_4_77.dataRows ++ (FastCompact235_4_89.dataRows ++ (FastCompact235_4_101.dataRows ++ (FastCompact235_4_113.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 4 0 5 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 4 5 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_5.valid,FastCompact235_4_5.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 17 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_17.valid,FastCompact235_4_17.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 29 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_29.valid,FastCompact235_4_29.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 41 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_41.valid,FastCompact235_4_41.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 53 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_53.valid,FastCompact235_4_53.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 65 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_65.valid,FastCompact235_4_65.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 77 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_77.valid,FastCompact235_4_77.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 89 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_89.valid,FastCompact235_4_89.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 101 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_101.valid,FastCompact235_4_101.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 113 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_4_113.valid,FastCompact235_4_113.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 4 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 4 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 4≤a) (B : a≤4) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 4 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_4
