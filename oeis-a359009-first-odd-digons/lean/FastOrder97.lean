import FastProof97_1
import FastProof97_2
import FastProof97_3
import FastProof97_4
import FastProof97_5
import FastProof97_6
import FastProof97_7
import FastProof97_8
import FastProof97_9
import FastProof97_10
import FastProof97_11
import FastProof97_12
import FastProof97_13
import FastProof97_14
import FastProof97_15
import FastProof97_16
import FastProof97_17
import FastProof97_18
import FastProof97_19
import FastProof97_20
import FastProof97_21
import FastProof97_22
import FastProof97_23
import FastProof97_24
import FastProof97_25
import FastProof97_26
import FastProof97_27
import FastProof97_28
import FastProof97_29
import FastProof97_30
import FastProof97_31
import FastProof97_32
import FastProof97_33
import FastProof97_34
import FastProof97_35
import FastProof97_36
import FastProof97_37
import FastProof97_38
import FastProof97_39
import FastProof97_40
import FastProof97_41
import FastProof97_42
import FastProof97_43
import FastProof97_44
import FastProof97_45
import FastProof97_46
import FastProof97_47

namespace A359009.FastOrder97
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices97 FastTree97
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 97).2=0)
    (H : ∀ i : Int,0<i→i<97→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<97)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 97 a b) :
    special a b c=true∨CutOrSingle 97 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤47 := by omega
  by_cases HB23 : a≤23
  · by_cases HB11 : a≤11
    · by_cases HB5 : a≤5
      · by_cases HB2 : a≤2
        · by_cases HB1 : a≤1
          · exact FastProof97_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · exact FastProof97_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB3 : a≤3
          · exact FastProof97_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof97_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB8 : a≤8
        · by_cases HB6 : a≤6
          · exact FastProof97_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof97_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · exact FastProof97_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof97_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB17 : a≤17
      · by_cases HB14 : a≤14
        · by_cases HB12 : a≤12
          · exact FastProof97_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof97_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · exact FastProof97_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof97_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB20 : a≤20
        · by_cases HB18 : a≤18
          · exact FastProof97_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof97_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · exact FastProof97_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof97_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB35 : a≤35
    · by_cases HB29 : a≤29
      · by_cases HB26 : a≤26
        · by_cases HB24 : a≤24
          · exact FastProof97_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof97_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB27 : a≤27
          · exact FastProof97_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof97_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB32 : a≤32
        · by_cases HB30 : a≤30
          · exact FastProof97_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof97_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · exact FastProof97_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof97_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB41 : a≤41
      · by_cases HB38 : a≤38
        · by_cases HB36 : a≤36
          · exact FastProof97_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof97_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · exact FastProof97_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof97_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB44 : a≤44
        · by_cases HB42 : a≤42
          · exact FastProof97_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof97_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · exact FastProof97_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof97_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof97_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder97
