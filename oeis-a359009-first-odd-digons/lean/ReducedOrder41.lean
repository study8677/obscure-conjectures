import Reduced41_1
import Reduced41_5
import Reduced41_9
import Reduced41_13
import Reduced41_17

namespace A359009.ReducedOrder41
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices41
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 41).2=0)
    (H : ∀ i : Int,0<i→i<41→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<41)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 41 a b) :
    CutOrSingle 41 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤4
  · exact Reduced41_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K5 : a≤8
  · exact Reduced41_5.safe _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K9 : a≤12
  · exact Reduced41_9.safe _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K13 : a≤16
  · exact Reduced41_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K17 : a≤19
  · exact Reduced41_17.safe _ V a b c (by omega) K17 ab bc cn lc uc
  omega

end A359009.ReducedOrder41
