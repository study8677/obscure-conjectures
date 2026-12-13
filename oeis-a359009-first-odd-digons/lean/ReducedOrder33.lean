import Reduced33_1
import Reduced33_4
import Reduced33_7
import Reduced33_10
import Reduced33_13

namespace A359009.ReducedOrder33
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices33
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 33).2=0)
    (H : ∀ i : Int,0<i→i<33→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<33)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 33 a b) :
    CutOrSingle 33 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤3
  · exact Reduced33_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K4 : a≤6
  · exact Reduced33_4.safe _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K7 : a≤9
  · exact Reduced33_7.safe _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K10 : a≤12
  · exact Reduced33_10.safe _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K13 : a≤15
  · exact Reduced33_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  omega

end A359009.ReducedOrder33
