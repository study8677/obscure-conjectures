import FastProof75_1
import FastProof75_2
import FastProof75_3
import FastProof75_4
import FastProof75_5
import FastProof75_6
import FastProof75_7
import FastProof75_8
import FastProof75_9
import FastProof75_10
import FastProof75_11
import FastProof75_12
import FastProof75_13
import FastProof75_14
import FastProof75_15
import FastProof75_16
import FastProof75_17
import FastProof75_18
import FastProof75_19
import FastProof75_20
import FastProof75_21
import FastProof75_22
import FastProof75_23
import FastProof75_24
import FastProof75_25
import FastProof75_26
import FastProof75_27
import FastProof75_28
import FastProof75_29
import FastProof75_30
import FastProof75_31
import FastProof75_32
import FastProof75_33
import FastProof75_34
import FastProof75_35
import FastProof75_36

namespace A359009.FastOrder75
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices75 FastTree75
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 75).2=0)
    (H : ∀ i : Int,0<i→i<75→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<75)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 75 a b) :
    special a b c=true∨CutOrSingle 75 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤36 := by omega
  by_cases HB18 : a≤18
  · by_cases HB9 : a≤9
    · by_cases HB4 : a≤4
      · by_cases HB2 : a≤2
        · by_cases HB1 : a≤1
          · exact FastProof75_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB3 : a≤3
          · exact FastProof75_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB6 : a≤6
        · by_cases HB5 : a≤5
          · exact FastProof75_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB7 : a≤7
          · exact FastProof75_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof75_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof75_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB13 : a≤13
      · by_cases HB11 : a≤11
        · by_cases HB10 : a≤10
          · exact FastProof75_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB12 : a≤12
          · exact FastProof75_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB15 : a≤15
        · by_cases HB14 : a≤14
          · exact FastProof75_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · exact FastProof75_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof75_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof75_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB27 : a≤27
    · by_cases HB22 : a≤22
      · by_cases HB20 : a≤20
        · by_cases HB19 : a≤19
          · exact FastProof75_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · exact FastProof75_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB24 : a≤24
        · by_cases HB23 : a≤23
          · exact FastProof75_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · exact FastProof75_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof75_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof75_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB31 : a≤31
      · by_cases HB29 : a≤29
        · by_cases HB28 : a≤28
          · exact FastProof75_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · exact FastProof75_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB33 : a≤33
        · by_cases HB32 : a≤32
          · exact FastProof75_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof75_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · exact FastProof75_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof75_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof75_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder75
