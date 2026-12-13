import FastTree187
import FastReducedQuadratic

namespace A359009.FastProof187_85
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices187 FastTree187
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(172,35514),(173,35515),(174,35516),(175,35517),(176,35518),(177,35519),(178,35520),(179,35521),(180,35522),(181,35429),(182,35429),(184,35429),(186,35429),(187,35429)],[(173,35515),(174,35516),(175,35517),(176,35518),(177,35519),(178,35520),(179,35521),(180,35522),(181,35523),(182,35430),(183,35430),(185,35430),(186,35430)],[(174,35516),(175,35517),(176,35518),(177,35519),(178,35520),(179,35521),(180,35522),(181,35523),(182,35524),(183,35431),(184,35431),(185,35431)],[(175,35517),(176,35518),(177,35519),(178,35520),(179,35521),(180,35522),(181,35523),(182,35524),(183,35525),(184,35432)],[(176,35518),(177,35519),(178,35520),(179,35521),(180,35522),(181,35523),(182,35524),(183,35525)],[(177,35519),(178,35520),(179,35521),(180,35522),(181,35523),(182,35524)],[(178,35520),(179,35521),(180,35522),(181,35523)],[(179,35521),(180,35522)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 187 data special 85 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<187,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 85≤a) (B : a≤85) (ab : a<b) (bc : b<c) (cn : c<187)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 187 a b) :
    special a b c=true∨CutOrSingle 187 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 187 data P (tree_support P M) data_size data_wf special rows 85 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof187_85
