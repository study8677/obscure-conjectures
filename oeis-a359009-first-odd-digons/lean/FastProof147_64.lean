import FastTree147
import FastReducedQuadratic

namespace A359009.FastProof147_64
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(131,22031),(132,22034),(133,22035),(134,22036),(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,21968),(141,21968),(143,21968),(145,21968),(147,21969)],[(131,22033),(132,22034),(133,22035),(134,22036),(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,21969),(142,21969),(144,21968),(146,21968)],[(132,22034),(133,22035),(134,22036),(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,21970),(143,21970),(145,21970)],[(133,22035),(134,22036),(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,22044),(143,21971),(144,21971)],[(134,22036),(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,22044),(143,22045)],[(135,22037),(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,22044)],[(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043)],[(137,22039),(138,22040),(139,22041),(140,22042)],[(138,22040),(139,22041)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 147 data special 64 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<147,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 64≤a) (B : a≤64) (ab : a<b) (bc : b<c) (cn : c<147)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 147 a b) :
    special a b c=true∨CutOrSingle 147 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 147 data P (tree_support P M) data_size data_wf special rows 64 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof147_64
