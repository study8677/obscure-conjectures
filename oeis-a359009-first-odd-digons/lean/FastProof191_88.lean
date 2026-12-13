import FastTree191
import FastReducedQuadratic

namespace A359009.FastProof191_88
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices191 FastTree191
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(178,37040),(179,37041),(180,37042),(181,37043),(182,37044),(183,37045),(184,37046),(185,37047),(186,36952),(187,36952),(189,36952),(190,36952),(191,36952)],[(179,37041),(180,37042),(181,37043),(182,37044),(183,37045),(184,37046),(185,37047),(186,37048),(187,36953),(188,36953),(189,36953),(190,36953)],[(180,37042),(181,37043),(182,37044),(183,37045),(184,37046),(185,37047),(186,37048),(187,37049),(188,36954),(189,36954)],[(181,37043),(182,37044),(183,37045),(184,37046),(185,37047),(186,37048),(187,37049),(188,37050)],[(182,37044),(183,37045),(184,37046),(185,37047),(186,37048),(187,37049)],[(183,37045),(184,37046),(185,37047),(186,37048)],[(184,37046),(185,37047)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 191 data special 88 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<191,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 88≤a) (B : a≤88) (ab : a<b) (bc : b<c) (cn : c<191)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 191 a b) :
    special a b c=true∨CutOrSingle 191 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 191 data P (tree_support P M) data_size data_wf special rows 88 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof191_88
