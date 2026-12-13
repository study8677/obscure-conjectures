import FastProof93_1
import FastProof93_2
import FastProof93_3
import FastProof93_4
import FastProof93_5
import FastProof93_6
import FastProof93_7
import FastProof93_8
import FastProof93_9
import FastProof93_10
import FastProof93_11
import FastProof93_12
import FastProof93_13
import FastProof93_14
import FastProof93_15
import FastProof93_16
import FastProof93_17
import FastProof93_18
import FastProof93_19
import FastProof93_20
import FastProof93_21
import FastProof93_22
import FastProof93_23
import FastProof93_24
import FastProof93_25
import FastProof93_26
import FastProof93_27
import FastProof93_28
import FastProof93_29
import FastProof93_30
import FastProof93_31
import FastProof93_32
import FastProof93_33
import FastProof93_34
import FastProof93_35
import FastProof93_36
import FastProof93_37
import FastProof93_38
import FastProof93_39
import FastProof93_40
import FastProof93_41
import FastProof93_42
import FastProof93_43
import FastProof93_44
import FastProof93_45

namespace A359009.FastOrder93
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices93 FastTree93
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 93).2=0)
    (H : ∀ i : Int,0<i→i<93→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<93)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 93 a b) :
    special a b c=true∨CutOrSingle 93 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤1
  · exact FastProof93_1.certified _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K2 : a≤2
  · exact FastProof93_2.certified _ V a b c (by omega) K2 ab bc cn lc uc
  by_cases K3 : a≤3
  · exact FastProof93_3.certified _ V a b c (by omega) K3 ab bc cn lc uc
  by_cases K4 : a≤4
  · exact FastProof93_4.certified _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K5 : a≤5
  · exact FastProof93_5.certified _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K6 : a≤6
  · exact FastProof93_6.certified _ V a b c (by omega) K6 ab bc cn lc uc
  by_cases K7 : a≤7
  · exact FastProof93_7.certified _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K8 : a≤8
  · exact FastProof93_8.certified _ V a b c (by omega) K8 ab bc cn lc uc
  by_cases K9 : a≤9
  · exact FastProof93_9.certified _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K10 : a≤10
  · exact FastProof93_10.certified _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K11 : a≤11
  · exact FastProof93_11.certified _ V a b c (by omega) K11 ab bc cn lc uc
  by_cases K12 : a≤12
  · exact FastProof93_12.certified _ V a b c (by omega) K12 ab bc cn lc uc
  by_cases K13 : a≤13
  · exact FastProof93_13.certified _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K14 : a≤14
  · exact FastProof93_14.certified _ V a b c (by omega) K14 ab bc cn lc uc
  by_cases K15 : a≤15
  · exact FastProof93_15.certified _ V a b c (by omega) K15 ab bc cn lc uc
  by_cases K16 : a≤16
  · exact FastProof93_16.certified _ V a b c (by omega) K16 ab bc cn lc uc
  by_cases K17 : a≤17
  · exact FastProof93_17.certified _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K18 : a≤18
  · exact FastProof93_18.certified _ V a b c (by omega) K18 ab bc cn lc uc
  by_cases K19 : a≤19
  · exact FastProof93_19.certified _ V a b c (by omega) K19 ab bc cn lc uc
  by_cases K20 : a≤20
  · exact FastProof93_20.certified _ V a b c (by omega) K20 ab bc cn lc uc
  by_cases K21 : a≤21
  · exact FastProof93_21.certified _ V a b c (by omega) K21 ab bc cn lc uc
  by_cases K22 : a≤22
  · exact FastProof93_22.certified _ V a b c (by omega) K22 ab bc cn lc uc
  by_cases K23 : a≤23
  · exact FastProof93_23.certified _ V a b c (by omega) K23 ab bc cn lc uc
  by_cases K24 : a≤24
  · exact FastProof93_24.certified _ V a b c (by omega) K24 ab bc cn lc uc
  by_cases K25 : a≤25
  · exact FastProof93_25.certified _ V a b c (by omega) K25 ab bc cn lc uc
  by_cases K26 : a≤26
  · exact FastProof93_26.certified _ V a b c (by omega) K26 ab bc cn lc uc
  by_cases K27 : a≤27
  · exact FastProof93_27.certified _ V a b c (by omega) K27 ab bc cn lc uc
  by_cases K28 : a≤28
  · exact FastProof93_28.certified _ V a b c (by omega) K28 ab bc cn lc uc
  by_cases K29 : a≤29
  · exact FastProof93_29.certified _ V a b c (by omega) K29 ab bc cn lc uc
  by_cases K30 : a≤30
  · exact FastProof93_30.certified _ V a b c (by omega) K30 ab bc cn lc uc
  by_cases K31 : a≤31
  · exact FastProof93_31.certified _ V a b c (by omega) K31 ab bc cn lc uc
  by_cases K32 : a≤32
  · exact FastProof93_32.certified _ V a b c (by omega) K32 ab bc cn lc uc
  by_cases K33 : a≤33
  · exact FastProof93_33.certified _ V a b c (by omega) K33 ab bc cn lc uc
  by_cases K34 : a≤34
  · exact FastProof93_34.certified _ V a b c (by omega) K34 ab bc cn lc uc
  by_cases K35 : a≤35
  · exact FastProof93_35.certified _ V a b c (by omega) K35 ab bc cn lc uc
  by_cases K36 : a≤36
  · exact FastProof93_36.certified _ V a b c (by omega) K36 ab bc cn lc uc
  by_cases K37 : a≤37
  · exact FastProof93_37.certified _ V a b c (by omega) K37 ab bc cn lc uc
  by_cases K38 : a≤38
  · exact FastProof93_38.certified _ V a b c (by omega) K38 ab bc cn lc uc
  by_cases K39 : a≤39
  · exact FastProof93_39.certified _ V a b c (by omega) K39 ab bc cn lc uc
  by_cases K40 : a≤40
  · exact FastProof93_40.certified _ V a b c (by omega) K40 ab bc cn lc uc
  by_cases K41 : a≤41
  · exact FastProof93_41.certified _ V a b c (by omega) K41 ab bc cn lc uc
  by_cases K42 : a≤42
  · exact FastProof93_42.certified _ V a b c (by omega) K42 ab bc cn lc uc
  by_cases K43 : a≤43
  · exact FastProof93_43.certified _ V a b c (by omega) K43 ab bc cn lc uc
  by_cases K44 : a≤44
  · exact FastProof93_44.certified _ V a b c (by omega) K44 ab bc cn lc uc
  by_cases K45 : a≤45
  · exact FastProof93_45.certified _ V a b c (by omega) K45 ab bc cn lc uc
  omega
end A359009.FastOrder93
