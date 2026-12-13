import Reduced55_1
import Reduced55_2
import Reduced55_3
import Reduced55_4
import Reduced55_5
import Reduced55_6
import Reduced55_7
import Reduced55_8
import Reduced55_9
import Reduced55_10
import Reduced55_11
import Reduced55_12
import Reduced55_13
import Reduced55_14
import Reduced55_15
import Reduced55_16
import Reduced55_17
import Reduced55_18
import Reduced55_19
import Reduced55_20
import Reduced55_21
import Reduced55_22
import Reduced55_23
import Reduced55_24
import Reduced55_25
import Reduced55_26

namespace A359009.ReducedOrder55
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices55
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 55).2=0)
    (H : ∀ i : Int,0<i→i<55→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<55)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 55 a b) :
    CutOrSingle 55 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤1
  · exact Reduced55_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K2 : a≤2
  · exact Reduced55_2.safe _ V a b c (by omega) K2 ab bc cn lc uc
  by_cases K3 : a≤3
  · exact Reduced55_3.safe _ V a b c (by omega) K3 ab bc cn lc uc
  by_cases K4 : a≤4
  · exact Reduced55_4.safe _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K5 : a≤5
  · exact Reduced55_5.safe _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K6 : a≤6
  · exact Reduced55_6.safe _ V a b c (by omega) K6 ab bc cn lc uc
  by_cases K7 : a≤7
  · exact Reduced55_7.safe _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K8 : a≤8
  · exact Reduced55_8.safe _ V a b c (by omega) K8 ab bc cn lc uc
  by_cases K9 : a≤9
  · exact Reduced55_9.safe _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K10 : a≤10
  · exact Reduced55_10.safe _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K11 : a≤11
  · exact Reduced55_11.safe _ V a b c (by omega) K11 ab bc cn lc uc
  by_cases K12 : a≤12
  · exact Reduced55_12.safe _ V a b c (by omega) K12 ab bc cn lc uc
  by_cases K13 : a≤13
  · exact Reduced55_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K14 : a≤14
  · exact Reduced55_14.safe _ V a b c (by omega) K14 ab bc cn lc uc
  by_cases K15 : a≤15
  · exact Reduced55_15.safe _ V a b c (by omega) K15 ab bc cn lc uc
  by_cases K16 : a≤16
  · exact Reduced55_16.safe _ V a b c (by omega) K16 ab bc cn lc uc
  by_cases K17 : a≤17
  · exact Reduced55_17.safe _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K18 : a≤18
  · exact Reduced55_18.safe _ V a b c (by omega) K18 ab bc cn lc uc
  by_cases K19 : a≤19
  · exact Reduced55_19.safe _ V a b c (by omega) K19 ab bc cn lc uc
  by_cases K20 : a≤20
  · exact Reduced55_20.safe _ V a b c (by omega) K20 ab bc cn lc uc
  by_cases K21 : a≤21
  · exact Reduced55_21.safe _ V a b c (by omega) K21 ab bc cn lc uc
  by_cases K22 : a≤22
  · exact Reduced55_22.safe _ V a b c (by omega) K22 ab bc cn lc uc
  by_cases K23 : a≤23
  · exact Reduced55_23.safe _ V a b c (by omega) K23 ab bc cn lc uc
  by_cases K24 : a≤24
  · exact Reduced55_24.safe _ V a b c (by omega) K24 ab bc cn lc uc
  by_cases K25 : a≤25
  · exact Reduced55_25.safe _ V a b c (by omega) K25 ab bc cn lc uc
  by_cases K26 : a≤26
  · exact Reduced55_26.safe _ V a b c (by omega) K26 ab bc cn lc uc
  omega

end A359009.ReducedOrder55
