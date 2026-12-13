import FastTree193
import FastReducedBool

namespace A359009.FastProof193_88
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices193 FastTree193
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(178,370),(179,371),(180,372),(181,373),(182,374),(183,375),(184,376),(185,377),(186,378),(187,282),(188,282),(189,282),(190,282),(191,282),(192,282),(193,282)],[(179,371),(180,372),(181,373),(182,374),(183,375),(184,376),(185,377),(186,378),(187,379),(188,283),(189,283),(190,283),(191,283),(192,283)],[(180,372),(181,373),(182,374),(183,375),(184,376),(185,377),(186,378),(187,379),(188,380),(189,284),(190,284),(191,284)],[(181,373),(182,374),(183,375),(184,376),(185,377),(186,378),(187,379),(188,380),(189,381),(190,285)],[(182,374),(183,375),(184,376),(185,377),(186,378),(187,379),(188,380),(189,381)],[(183,375),(184,376),(185,377),(186,378),(187,379),(188,380)],[(184,376),(185,377),(186,378),(187,379)],[(185,377),(186,378)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 193 data special 88 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<193,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 88≤a) (B : a≤88) (ab : a<b) (bc : b<c) (cn : c<193)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 193 a b) :
    special a b c=true∨CutOrSingle 193 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 193 data P (tree_support P M) data_size data_wf special rows 88 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof193_88
