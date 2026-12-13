import FastProof79_1
import FastProof79_2
import FastProof79_3
import FastProof79_4
import FastProof79_5
import FastProof79_6
import FastProof79_7
import FastProof79_8
import FastProof79_9
import FastProof79_10
import FastProof79_11
import FastProof79_12
import FastProof79_13
import FastProof79_14
import FastProof79_15
import FastProof79_16
import FastProof79_17
import FastProof79_18
import FastProof79_19
import FastProof79_20
import FastProof79_21
import FastProof79_22
import FastProof79_23
import FastProof79_24
import FastProof79_25
import FastProof79_26
import FastProof79_27
import FastProof79_28
import FastProof79_29
import FastProof79_30
import FastProof79_31
import FastProof79_32
import FastProof79_33
import FastProof79_34
import FastProof79_35
import FastProof79_36
import FastProof79_37
import FastProof79_38

namespace A359009.FastOrder79
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices79 FastTree79
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 79).2=0)
    (H : ∀ i : Int,0<i→i<79→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<79)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 79 a b) :
    special a b c=true∨CutOrSingle 79 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤1
  · exact FastProof79_1.certified _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K2 : a≤2
  · exact FastProof79_2.certified _ V a b c (by omega) K2 ab bc cn lc uc
  by_cases K3 : a≤3
  · exact FastProof79_3.certified _ V a b c (by omega) K3 ab bc cn lc uc
  by_cases K4 : a≤4
  · exact FastProof79_4.certified _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K5 : a≤5
  · exact FastProof79_5.certified _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K6 : a≤6
  · exact FastProof79_6.certified _ V a b c (by omega) K6 ab bc cn lc uc
  by_cases K7 : a≤7
  · exact FastProof79_7.certified _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K8 : a≤8
  · exact FastProof79_8.certified _ V a b c (by omega) K8 ab bc cn lc uc
  by_cases K9 : a≤9
  · exact FastProof79_9.certified _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K10 : a≤10
  · exact FastProof79_10.certified _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K11 : a≤11
  · exact FastProof79_11.certified _ V a b c (by omega) K11 ab bc cn lc uc
  by_cases K12 : a≤12
  · exact FastProof79_12.certified _ V a b c (by omega) K12 ab bc cn lc uc
  by_cases K13 : a≤13
  · exact FastProof79_13.certified _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K14 : a≤14
  · exact FastProof79_14.certified _ V a b c (by omega) K14 ab bc cn lc uc
  by_cases K15 : a≤15
  · exact FastProof79_15.certified _ V a b c (by omega) K15 ab bc cn lc uc
  by_cases K16 : a≤16
  · exact FastProof79_16.certified _ V a b c (by omega) K16 ab bc cn lc uc
  by_cases K17 : a≤17
  · exact FastProof79_17.certified _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K18 : a≤18
  · exact FastProof79_18.certified _ V a b c (by omega) K18 ab bc cn lc uc
  by_cases K19 : a≤19
  · exact FastProof79_19.certified _ V a b c (by omega) K19 ab bc cn lc uc
  by_cases K20 : a≤20
  · exact FastProof79_20.certified _ V a b c (by omega) K20 ab bc cn lc uc
  by_cases K21 : a≤21
  · exact FastProof79_21.certified _ V a b c (by omega) K21 ab bc cn lc uc
  by_cases K22 : a≤22
  · exact FastProof79_22.certified _ V a b c (by omega) K22 ab bc cn lc uc
  by_cases K23 : a≤23
  · exact FastProof79_23.certified _ V a b c (by omega) K23 ab bc cn lc uc
  by_cases K24 : a≤24
  · exact FastProof79_24.certified _ V a b c (by omega) K24 ab bc cn lc uc
  by_cases K25 : a≤25
  · exact FastProof79_25.certified _ V a b c (by omega) K25 ab bc cn lc uc
  by_cases K26 : a≤26
  · exact FastProof79_26.certified _ V a b c (by omega) K26 ab bc cn lc uc
  by_cases K27 : a≤27
  · exact FastProof79_27.certified _ V a b c (by omega) K27 ab bc cn lc uc
  by_cases K28 : a≤28
  · exact FastProof79_28.certified _ V a b c (by omega) K28 ab bc cn lc uc
  by_cases K29 : a≤29
  · exact FastProof79_29.certified _ V a b c (by omega) K29 ab bc cn lc uc
  by_cases K30 : a≤30
  · exact FastProof79_30.certified _ V a b c (by omega) K30 ab bc cn lc uc
  by_cases K31 : a≤31
  · exact FastProof79_31.certified _ V a b c (by omega) K31 ab bc cn lc uc
  by_cases K32 : a≤32
  · exact FastProof79_32.certified _ V a b c (by omega) K32 ab bc cn lc uc
  by_cases K33 : a≤33
  · exact FastProof79_33.certified _ V a b c (by omega) K33 ab bc cn lc uc
  by_cases K34 : a≤34
  · exact FastProof79_34.certified _ V a b c (by omega) K34 ab bc cn lc uc
  by_cases K35 : a≤35
  · exact FastProof79_35.certified _ V a b c (by omega) K35 ab bc cn lc uc
  by_cases K36 : a≤36
  · exact FastProof79_36.certified _ V a b c (by omega) K36 ab bc cn lc uc
  by_cases K37 : a≤37
  · exact FastProof79_37.certified _ V a b c (by omega) K37 ab bc cn lc uc
  by_cases K38 : a≤38
  · exact FastProof79_38.certified _ V a b c (by omega) K38 ab bc cn lc uc
  omega
end A359009.FastOrder79
