import Reduced39_1
import Reduced39_5
import Reduced39_9
import Reduced39_13
import Reduced39_17

namespace A359009.ReducedOrder39
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices39
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 39).2=0)
    (H : ∀ i : Int,0<i→i<39→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<39)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 39 a b) :
    CutOrSingle 39 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤4
  · exact Reduced39_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K5 : a≤8
  · exact Reduced39_5.safe _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K9 : a≤12
  · exact Reduced39_9.safe _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K13 : a≤16
  · exact Reduced39_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K17 : a≤18
  · exact Reduced39_17.safe _ V a b c (by omega) K17 ab bc cn lc uc
  omega

end A359009.ReducedOrder39
