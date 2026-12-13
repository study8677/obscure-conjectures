import FastTree235
import FastSignedChunks
import FastCompact235_6_7
import FastCompact235_6_19
import FastCompact235_6_31
import FastCompact235_6_43
import FastCompact235_6_55
import FastCompact235_6_67
import FastCompact235_6_79
import FastCompact235_6_91
import FastCompact235_6_103
import FastCompact235_6_115

namespace A359009.FastProof235_6
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices235 FastTree235
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedSigned.Rows := [List.replicate 7 [] ++ (FastCompact235_6_7.dataRows ++ (FastCompact235_6_19.dataRows ++ (FastCompact235_6_31.dataRows ++ (FastCompact235_6_43.dataRows ++ (FastCompact235_6_55.dataRows ++ (FastCompact235_6_67.dataRows ++ (FastCompact235_6_79.dataRows ++ (FastCompact235_6_91.dataRows ++ (FastCompact235_6_103.dataRows ++ (FastCompact235_6_115.dataRows ++ (List.replicate 117 [])))))))))))]
theorem checked : FastReducedSigned.checkBlocks s 235 data special 6 rows=true := by
  change (FastReducedSigned.checkRows s 235 data special 6 0 (List.replicate 7 [] ++ (FastCompact235_6_7.dataRows ++ (FastCompact235_6_19.dataRows ++ (FastCompact235_6_31.dataRows ++ (FastCompact235_6_43.dataRows ++ (FastCompact235_6_55.dataRows ++ (FastCompact235_6_67.dataRows ++ (FastCompact235_6_79.dataRows ++ (FastCompact235_6_91.dataRows ++ (FastCompact235_6_103.dataRows ++ (FastCompact235_6_115.dataRows ++ (List.replicate 117 [])))))))))))) && true)=true
  rw [Bool.and_true,FastSignedChunks.checkRows_append,FastSignedChunks.empty_prefix s 235 data special 6 0 7 (by decide),
    Bool.true_and,List.length_replicate]
  change FastReducedSigned.checkRows s 235 data special 6 7 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_7.valid,FastCompact235_6_7.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 19 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_19.valid,FastCompact235_6_19.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 31 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_31.valid,FastCompact235_6_31.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 43 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_43.valid,FastCompact235_6_43.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 55 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_55.valid,FastCompact235_6_55.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 67 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_67.valid,FastCompact235_6_67.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 79 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_79.valid,FastCompact235_6_79.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 91 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_91.valid,FastCompact235_6_91.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 103 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_103.valid,FastCompact235_6_103.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 115 _=true
  rw [FastSignedChunks.checkRows_append,FastCompact235_6_115.valid,FastCompact235_6_115.count,Bool.true_and]
  change FastReducedSigned.checkRows s 235 data special 6 118 _=true
  exact FastSignedChunks.empty_suffix s 235 data special 6 118 117 (by decide) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<235,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 6≤a) (B : a≤6) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedSigned.blocks_sound (by decide) 235 data P (tree_support P M) data_size data_wf special rows 6 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof235_6
