import FastTree185
import FastReducedQuadratic

namespace A359009.FastProof185_84
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices185 FastTree185
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(170,34764),(171,34765),(172,34766),(173,34767),(174,34768),(175,34769),(176,34770),(177,34771),(178,34772),(179,34680),(180,34680),(182,34680),(184,34680),(185,34680)],[(171,34765),(172,34766),(173,34767),(174,34768),(175,34769),(176,34770),(177,34771),(178,34772),(179,34773),(180,34681),(181,34681),(183,34681),(184,34681)],[(172,34766),(173,34767),(174,34768),(175,34769),(176,34770),(177,34771),(178,34772),(179,34773),(180,34774),(181,34682),(182,34682),(183,34682)],[(173,34767),(174,34768),(175,34769),(176,34770),(177,34771),(178,34772),(179,34773),(180,34774),(181,34775),(182,34683)],[(174,34768),(175,34769),(176,34770),(177,34771),(178,34772),(179,34773),(180,34774),(181,34775)],[(175,34769),(176,34770),(177,34771),(178,34772),(179,34773),(180,34774)],[(176,34770),(177,34771),(178,34772),(179,34773)],[(177,34771),(178,34772)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 185 data special 84 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<185,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 84≤a) (B : a≤84) (ab : a<b) (bc : b<c) (cn : c<185)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 185 a b) :
    special a b c=true∨CutOrSingle 185 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 185 data P (tree_support P M) data_size data_wf special rows 84 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof185_84
