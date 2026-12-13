import FastTree147
import FastReducedQuadratic

namespace A359009.FastProof147_67
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices147 FastTree147
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(136,22038),(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,22044),(143,21971),(144,21971),(145,21971),(146,21971),(147,21971)],[(137,22039),(138,22040),(139,22041),(140,22042),(141,22043),(142,22044),(143,22045),(144,21972),(145,21972),(146,21972)],[(138,22040),(139,22041),(140,22042),(141,22043),(142,22044),(143,22045),(144,22046),(145,21973)],[(139,22041),(140,22042),(141,22043),(142,22044),(143,22045),(144,22046)],[(140,22042),(141,22043),(142,22044),(143,22045)],[(141,22043),(142,22044)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 147 data special 67 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<147,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 67≤a) (B : a≤67) (ab : a<b) (bc : b<c) (cn : c<147)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 147 a b) :
    special a b c=true∨CutOrSingle 147 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 147 data P (tree_support P M) data_size data_wf special rows 67 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof147_67
