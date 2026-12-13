import FastTree155
import FastReducedQuadratic

namespace A359009.FastProof155_68
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices155 FastTree155
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(138,24472),(139,24473),(140,24474),(141,24475),(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24404),(149,24404),(151,24404),(153,24404),(155,24405)],[(139,24473),(140,24474),(141,24475),(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24405),(150,24405),(152,24404),(154,24404)],[(140,24474),(141,24475),(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24406),(151,24406),(153,24406)],[(141,24475),(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24407),(152,24407)],[(142,24476),(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484),(151,24485)],[(143,24477),(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483),(150,24484)],[(144,24478),(145,24479),(146,24480),(147,24481),(148,24482),(149,24483)],[(145,24479),(146,24480),(147,24481),(148,24482)],[(146,24480),(147,24481)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 155 data special 68 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<155,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 68≤a) (B : a≤68) (ab : a<b) (bc : b<c) (cn : c<155)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 155 a b) :
    special a b c=true∨CutOrSingle 155 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 155 data P (tree_support P M) data_size data_wf special rows 68 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof155_68
