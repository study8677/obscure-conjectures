import FastTree71
import FastReducedBool

namespace A359009.FastProof71_27
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices71 FastTree71
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedBool.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(57,126),(59,128),(61,125),(62,132),(63,133),(64,134),(65,99),(66,99),(67,99),(68,99),(69,99),(70,99),(71,99)],[(58,127),(60,126),(61,131),(62,132),(63,133),(64,134),(65,135),(66,100),(67,100),(68,100),(69,100),(70,100)],[(59,128),(61,127),(62,132),(63,133),(64,134),(65,135),(66,136),(67,101),(68,101),(69,101)],[(60,129),(62,128),(63,133),(64,134),(65,135),(66,136),(67,137),(68,102)],[(61,129),(62,132),(63,133),(64,134),(65,135),(66,136),(67,137)],[(61,131),(62,132),(63,133),(64,134),(65,135),(66,136)],[(62,132),(63,133),(64,134),(65,135)],[(63,133),(64,134)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedBool.checkBlocks s 71 data special 27 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<71,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 27≤a) (B : a≤27) (ab : a<b) (bc : b<c) (cn : c<71)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 71 a b) :
    special a b c=true∨CutOrSingle 71 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedBool.blocks_sound (by decide) 71 data P (tree_support P M) data_size data_wf special rows 27 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof71_27
