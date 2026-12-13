import FastProof91_1
import FastProof91_2
import FastProof91_3
import FastProof91_4
import FastProof91_5
import FastProof91_6
import FastProof91_7
import FastProof91_8
import FastProof91_9
import FastProof91_10
import FastProof91_11
import FastProof91_12
import FastProof91_13
import FastProof91_14
import FastProof91_15
import FastProof91_16
import FastProof91_17
import FastProof91_18
import FastProof91_19
import FastProof91_20
import FastProof91_21
import FastProof91_22
import FastProof91_23
import FastProof91_24
import FastProof91_25
import FastProof91_26
import FastProof91_27
import FastProof91_28
import FastProof91_29
import FastProof91_30
import FastProof91_31
import FastProof91_32
import FastProof91_33
import FastProof91_34
import FastProof91_35
import FastProof91_36
import FastProof91_37
import FastProof91_38
import FastProof91_39
import FastProof91_40
import FastProof91_41
import FastProof91_42
import FastProof91_43
import FastProof91_44

namespace A359009.FastOrder91
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices91 FastTree91
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 91).2=0)
    (H : ∀ i : Int,0<i→i<91→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<91)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 91 a b) :
    special a b c=true∨CutOrSingle 91 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  by_cases K1 : a≤1
  · exact FastProof91_1.certified _ V a b c (by omega) K1 ab bc cn lc uc
  by_cases K2 : a≤2
  · exact FastProof91_2.certified _ V a b c (by omega) K2 ab bc cn lc uc
  by_cases K3 : a≤3
  · exact FastProof91_3.certified _ V a b c (by omega) K3 ab bc cn lc uc
  by_cases K4 : a≤4
  · exact FastProof91_4.certified _ V a b c (by omega) K4 ab bc cn lc uc
  by_cases K5 : a≤5
  · exact FastProof91_5.certified _ V a b c (by omega) K5 ab bc cn lc uc
  by_cases K6 : a≤6
  · exact FastProof91_6.certified _ V a b c (by omega) K6 ab bc cn lc uc
  by_cases K7 : a≤7
  · exact FastProof91_7.certified _ V a b c (by omega) K7 ab bc cn lc uc
  by_cases K8 : a≤8
  · exact FastProof91_8.certified _ V a b c (by omega) K8 ab bc cn lc uc
  by_cases K9 : a≤9
  · exact FastProof91_9.certified _ V a b c (by omega) K9 ab bc cn lc uc
  by_cases K10 : a≤10
  · exact FastProof91_10.certified _ V a b c (by omega) K10 ab bc cn lc uc
  by_cases K11 : a≤11
  · exact FastProof91_11.certified _ V a b c (by omega) K11 ab bc cn lc uc
  by_cases K12 : a≤12
  · exact FastProof91_12.certified _ V a b c (by omega) K12 ab bc cn lc uc
  by_cases K13 : a≤13
  · exact FastProof91_13.certified _ V a b c (by omega) K13 ab bc cn lc uc
  by_cases K14 : a≤14
  · exact FastProof91_14.certified _ V a b c (by omega) K14 ab bc cn lc uc
  by_cases K15 : a≤15
  · exact FastProof91_15.certified _ V a b c (by omega) K15 ab bc cn lc uc
  by_cases K16 : a≤16
  · exact FastProof91_16.certified _ V a b c (by omega) K16 ab bc cn lc uc
  by_cases K17 : a≤17
  · exact FastProof91_17.certified _ V a b c (by omega) K17 ab bc cn lc uc
  by_cases K18 : a≤18
  · exact FastProof91_18.certified _ V a b c (by omega) K18 ab bc cn lc uc
  by_cases K19 : a≤19
  · exact FastProof91_19.certified _ V a b c (by omega) K19 ab bc cn lc uc
  by_cases K20 : a≤20
  · exact FastProof91_20.certified _ V a b c (by omega) K20 ab bc cn lc uc
  by_cases K21 : a≤21
  · exact FastProof91_21.certified _ V a b c (by omega) K21 ab bc cn lc uc
  by_cases K22 : a≤22
  · exact FastProof91_22.certified _ V a b c (by omega) K22 ab bc cn lc uc
  by_cases K23 : a≤23
  · exact FastProof91_23.certified _ V a b c (by omega) K23 ab bc cn lc uc
  by_cases K24 : a≤24
  · exact FastProof91_24.certified _ V a b c (by omega) K24 ab bc cn lc uc
  by_cases K25 : a≤25
  · exact FastProof91_25.certified _ V a b c (by omega) K25 ab bc cn lc uc
  by_cases K26 : a≤26
  · exact FastProof91_26.certified _ V a b c (by omega) K26 ab bc cn lc uc
  by_cases K27 : a≤27
  · exact FastProof91_27.certified _ V a b c (by omega) K27 ab bc cn lc uc
  by_cases K28 : a≤28
  · exact FastProof91_28.certified _ V a b c (by omega) K28 ab bc cn lc uc
  by_cases K29 : a≤29
  · exact FastProof91_29.certified _ V a b c (by omega) K29 ab bc cn lc uc
  by_cases K30 : a≤30
  · exact FastProof91_30.certified _ V a b c (by omega) K30 ab bc cn lc uc
  by_cases K31 : a≤31
  · exact FastProof91_31.certified _ V a b c (by omega) K31 ab bc cn lc uc
  by_cases K32 : a≤32
  · exact FastProof91_32.certified _ V a b c (by omega) K32 ab bc cn lc uc
  by_cases K33 : a≤33
  · exact FastProof91_33.certified _ V a b c (by omega) K33 ab bc cn lc uc
  by_cases K34 : a≤34
  · exact FastProof91_34.certified _ V a b c (by omega) K34 ab bc cn lc uc
  by_cases K35 : a≤35
  · exact FastProof91_35.certified _ V a b c (by omega) K35 ab bc cn lc uc
  by_cases K36 : a≤36
  · exact FastProof91_36.certified _ V a b c (by omega) K36 ab bc cn lc uc
  by_cases K37 : a≤37
  · exact FastProof91_37.certified _ V a b c (by omega) K37 ab bc cn lc uc
  by_cases K38 : a≤38
  · exact FastProof91_38.certified _ V a b c (by omega) K38 ab bc cn lc uc
  by_cases K39 : a≤39
  · exact FastProof91_39.certified _ V a b c (by omega) K39 ab bc cn lc uc
  by_cases K40 : a≤40
  · exact FastProof91_40.certified _ V a b c (by omega) K40 ab bc cn lc uc
  by_cases K41 : a≤41
  · exact FastProof91_41.certified _ V a b c (by omega) K41 ab bc cn lc uc
  by_cases K42 : a≤42
  · exact FastProof91_42.certified _ V a b c (by omega) K42 ab bc cn lc uc
  by_cases K43 : a≤43
  · exact FastProof91_43.certified _ V a b c (by omega) K43 ab bc cn lc uc
  by_cases K44 : a≤44
  · exact FastProof91_44.certified _ V a b c (by omega) K44 ab bc cn lc uc
  omega
end A359009.FastOrder91
