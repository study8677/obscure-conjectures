import Reduced47_1
import Reduced47_5
import Reduced47_9
import Reduced47_13
import Reduced47_17
import Reduced47_21

namespace A359009.ReducedOrder47
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices47
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 47).2=0)
    (H : ∀ i : Int,0<i→i<47→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<47)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 47 a b) :
    CutOrSingle 47 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤4
  · exact Reduced47_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K5 : a≤8
  · exact Reduced47_5.safe _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K9 : a≤12
  · exact Reduced47_9.safe _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K13 : a≤16
  · exact Reduced47_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K17 : a≤20
  · exact Reduced47_17.safe _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K21 : a≤22
  · exact Reduced47_21.safe _ V a b c (by omega) K21 ab bc cn lc uc
  omega

end A359009.ReducedOrder47
