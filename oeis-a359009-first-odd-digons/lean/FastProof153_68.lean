import FastTree153
import FastReducedQuadratic

namespace A359009.FastProof153_68
open Lean.Grind Std A401089 ComplexPair OrderedRing
open FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay
open Vertices153 FastTree153
set_option maxRecDepth 65536
set_option maxHeartbeats 0

noncomputable def rows : List FastReducedQuadratic.Rows := [[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[(138,23852),(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23784),(148,23784),(150,23784),(152,23784),(153,23784)],[(139,23853),(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23785),(149,23785),(151,23785),(152,23785)],[(140,23854),(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862),(149,23786),(150,23786),(151,23786)],[(141,23855),(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862),(149,23863),(150,23787)],[(142,23856),(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862),(149,23863)],[(143,23857),(144,23858),(145,23859),(146,23860),(147,23861),(148,23862)],[(144,23858),(145,23859),(146,23860),(147,23861)],[(145,23859),(146,23860)],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]]
theorem checked : FastReducedQuadratic.checkBlocks s 153 data special 68 rows=true := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem certified (P : Nat→ComplexPair R) (M : ∀ i<153,Covers s (boxAt boxes i) (P i))
    (a b c : Nat) (L : 68≤a) (B : a≤68) (ab : a<b) (bc : b<c) (cn : c<153)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 153 a b) :
    special a b c=true∨CutOrSingle 153 P a b c := by
  have T : rows.length=1 := rfl
  exact FastReducedQuadratic.blocks_sound (by decide) 153 data P (tree_support P M) data_size data_wf special rows 68 checked
    a b c L (Nat.lt_of_le_of_lt B (by rw [T]; decide)) ab bc cn lc uc

end A359009.FastProof153_68
