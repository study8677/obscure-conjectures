import FastTree153
import FastReducedQuadratic

namespace A359009.FastProof153_67
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(137,23849),(138,23852),(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23783),(147,23783),(149,23783),(151,23783),(153,23784)],[(137,23851),(138,23852),(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23784),(148,23784),(150,23783),(152,23783)],[(138,23852),(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23785),(149,23785),(151,23785)],[(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862),(149,23786),(150,23786)],[(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862),(149,23863)],[(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862)],[(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861)],[(143,23857),(144,23858),(145,23859),(146,23860)],[(144,23858),(145,23859)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 153 data special 67 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<153,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 67≤a) (B : a≤67) (ab : a<b) (bc : b<c) (cn : c<153)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 153 a b) :
    special a b c=true∨CutOrSingle 153 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 153 data P (tree_support P M) data_size data_wf special rows 67 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof153_67
