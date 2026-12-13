import FastTree181
import FastReducedQuadratic

namespace A359009.FastProof181_83
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices181 FastTree181
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(168,33290),(169,33291),(170,33292),(171,33293),(172,33294),(173,33295),(174,33296),(175,33297),(176,33207),(177,33207),(179,33207),(180,33207),(181,33207)],[(169,33291),(170,33292),(171,33293),(172,33294),(173,33295),(174,33296),(175,33297),(176,33298),(177,33208),(178,33208),(179,33208),(180,33208)],[(170,33292),(171,33293),(172,33294),(173,33295),(174,33296),(175,33297),(176,33298),(177,33299),(178,33209),(179,33209)],[(171,33293),(172,33294),(173,33295),(174,33296),(175,33297),(176,33298),(177,33299),(178,33300)],[(172,33294),(173,33295),(174,33296),(175,33297),(176,33298),(177,33299)],[(173,33295),(174,33296),(175,33297),(176,33298)],[(174,33296),(175,33297)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 181 data special 83 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<181,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 83≤a) (B : a≤83) (ab : a<b) (bc : b<c) (cn : c<181)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 181 a b) :
    special a b c=true∨CutOrSingle 181 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 181 data P (tree_support P M) data_size data_wf special rows 83 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof181_83
