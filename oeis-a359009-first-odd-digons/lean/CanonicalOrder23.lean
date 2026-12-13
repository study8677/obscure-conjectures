import Vertices23
import Canon23_1
import Canon23_10
import Canon23_19

namespace A359009.CanonicalOrder23
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay Vertices23

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_canonical (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 23).2=0)
    (H : ∀ i : Int,0<i→i<23→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<23) :
    CutOrSingle 23 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  by_cases K1 : a≤9
  · exact Canon23_1.safe _ V a b c (by omega) K1 ab bc cn
  by_cases K10 : a≤18
  · exact Canon23_10.safe _ V a b c (by omega) K10 ab bc cn
  by_cases K19 : a≤20
  · exact Canon23_19.safe _ V a b c (by omega) K19 ab bc cn
  omega

end A359009.CanonicalOrder23
