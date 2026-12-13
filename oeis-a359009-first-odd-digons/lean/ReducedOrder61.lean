import Reduced61_1
import Reduced61_2
import Reduced61_3
import Reduced61_4
import Reduced61_5
import Reduced61_6
import Reduced61_7
import Reduced61_8
import Reduced61_9
import Reduced61_10
import Reduced61_11
import Reduced61_12
import Reduced61_13
import Reduced61_14
import Reduced61_15
import Reduced61_16
import Reduced61_17
import Reduced61_18
import Reduced61_19
import Reduced61_20
import Reduced61_21
import Reduced61_22
import Reduced61_23
import Reduced61_24
import Reduced61_25
import Reduced61_26
import Reduced61_27
import Reduced61_28
import Reduced61_29

namespace A359009.ReducedOrder61
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices61
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 61).2=0)
    (H : ∀ i : Int,0<i→i<61→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<61)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 61 a b) :
    CutOrSingle 61 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤1
  · exact Reduced61_1.safe _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K2 : a≤2
  · exact Reduced61_2.safe _ V a b c (by omega) K2 ab bc cn lc uc
  by_cases K3 : a≤3
  · exact Reduced61_3.safe _ V a b c (by omega) K3 ab bc cn lc uc
  by_cases K4 : a≤4
  · exact Reduced61_4.safe _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K5 : a≤5
  · exact Reduced61_5.safe _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K6 : a≤6
  · exact Reduced61_6.safe _ V a b c (by omega) K6 ab bc cn lc uc
  by_cases K7 : a≤7
  · exact Reduced61_7.safe _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K8 : a≤8
  · exact Reduced61_8.safe _ V a b c (by omega) K8 ab bc cn lc uc
  by_cases K9 : a≤9
  · exact Reduced61_9.safe _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K10 : a≤10
  · exact Reduced61_10.safe _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K11 : a≤11
  · exact Reduced61_11.safe _ V a b c (by omega) K11 ab bc cn lc uc
  by_cases K12 : a≤12
  · exact Reduced61_12.safe _ V a b c (by omega) K12 ab bc cn lc uc
  by_cases K13 : a≤13
  · exact Reduced61_13.safe _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K14 : a≤14
  · exact Reduced61_14.safe _ V a b c (by omega) K14 ab bc cn lc uc
  by_cases K15 : a≤15
  · exact Reduced61_15.safe _ V a b c (by omega) K15 ab bc cn lc uc
  by_cases K16 : a≤16
  · exact Reduced61_16.safe _ V a b c (by omega) K16 ab bc cn lc uc
  by_cases K17 : a≤17
  · exact Reduced61_17.safe _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K18 : a≤18
  · exact Reduced61_18.safe _ V a b c (by omega) K18 ab bc cn lc uc
  by_cases K19 : a≤19
  · exact Reduced61_19.safe _ V a b c (by omega) K19 ab bc cn lc uc
  by_cases K20 : a≤20
  · exact Reduced61_20.safe _ V a b c (by omega) K20 ab bc cn lc uc
  by_cases K21 : a≤21
  · exact Reduced61_21.safe _ V a b c (by omega) K21 ab bc cn lc uc
  by_cases K22 : a≤22
  · exact Reduced61_22.safe _ V a b c (by omega) K22 ab bc cn lc uc
  by_cases K23 : a≤23
  · exact Reduced61_23.safe _ V a b c (by omega) K23 ab bc cn lc uc
  by_cases K24 : a≤24
  · exact Reduced61_24.safe _ V a b c (by omega) K24 ab bc cn lc uc
  by_cases K25 : a≤25
  · exact Reduced61_25.safe _ V a b c (by omega) K25 ab bc cn lc uc
  by_cases K26 : a≤26
  · exact Reduced61_26.safe _ V a b c (by omega) K26 ab bc cn lc uc
  by_cases K27 : a≤27
  · exact Reduced61_27.safe _ V a b c (by omega) K27 ab bc cn lc uc
  by_cases K28 : a≤28
  · exact Reduced61_28.safe _ V a b c (by omega) K28 ab bc cn lc uc
  by_cases K29 : a≤29
  · exact Reduced61_29.safe _ V a b c (by omega) K29 ab bc cn lc uc
  omega

end A359009.ReducedOrder61
