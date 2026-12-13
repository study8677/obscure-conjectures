import FastTree155
import FastReducedQuadratic

namespace A359009.FastProof155_70
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24406),(151,24406),(153,24406),(154,24406),(155,24406)],[(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24407),(152,24407),(153,24407),(154,24407)],[(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24485),(152,24408),(153,24408)],[(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24485),(152,24486)],[(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24485)],[(147,24481),(148,24482),(149,24483),(150,24484)],[(148,24482),(149,24483)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 155 data special 70 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<155,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 70≤a) (B : a≤70) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 155 data P (tree_support P M) data_size data_wf special rows 70 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof155_70
