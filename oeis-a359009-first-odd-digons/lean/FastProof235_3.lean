import FastTree235
import FastSignedChunks
import FastCompact235_3_4
import FastCompact235_3_16
import FastCompact235_3_28
import FastCompact235_3_40
import FastCompact235_3_52
import FastCompact235_3_64
import FastCompact235_3_76
import FastCompact235_3_88
import FastCompact235_3_100
import FastCompact235_3_112

namespace A359009.FastProof235_3
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 4 [] ++ (FastCompact235_3_4.dataRows ++ (FastCompact235_3_16.dataRows ++ (FastCompact235_3_28.dataRows ++ (FastCompact235_3_40.dataRows ++ (FastCompact235_3_52.dataRows ++ (FastCompact235_3_64.dataRows ++ (FastCompact235_3_76.dataRows ++ (FastCompact235_3_88.dataRows ++ (FastCompact235_3_100.dataRows ++ (FastCompact235_3_112.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 3 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 3 0 (List.replicate 4 [] ++ (FastCompact235_3_4.dataRows ++ (FastCompact235_3_16.dataRows ++ (FastCompact235_3_28.dataRows ++ (FastCompact235_3_40.dataRows ++ (FastCompact235_3_52.dataRows ++ (FastCompact235_3_64.dataRows ++ (FastCompact235_3_76.dataRows ++ (FastCompact235_3_88.dataRows ++ (FastCompact235_3_100.dataRows ++ (FastCompact235_3_112.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 3 0 4 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 3 4 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_4.valid,FastCompact235_3_4.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 16 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_16.valid,FastCompact235_3_16.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 28 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_28.valid,FastCompact235_3_28.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 40 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_40.valid,FastCompact235_3_40.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 52 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_52.valid,FastCompact235_3_52.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 64 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_64.valid,FastCompact235_3_64.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 76 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_76.valid,FastCompact235_3_76.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 88 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_88.valid,FastCompact235_3_88.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 100 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_100.valid,FastCompact235_3_100.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 112 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_3_112.valid,FastCompact235_3_112.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 3 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 3 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 3≤a) (B : a≤3) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 3 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_3
