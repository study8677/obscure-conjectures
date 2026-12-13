import FastProof113_1
import FastProof113_2
import FastProof113_3
import FastProof113_4
import FastProof113_5
import FastProof113_6
import FastProof113_7
import FastProof113_8
import FastProof113_9
import FastProof113_10
import FastProof113_11
import FastProof113_12
import FastProof113_13
import FastProof113_14
import FastProof113_15
import FastProof113_16
import FastProof113_17
import FastProof113_18
import FastProof113_19
import FastProof113_20
import FastProof113_21
import FastProof113_22
import FastProof113_23
import FastProof113_24
import FastProof113_25
import FastProof113_26
import FastProof113_27
import FastProof113_28
import FastProof113_29
import FastProof113_30
import FastProof113_31
import FastProof113_32
import FastProof113_33
import FastProof113_34
import FastProof113_35
import FastProof113_36
import FastProof113_37
import FastProof113_38
import FastProof113_39
import FastProof113_40
import FastProof113_41
import FastProof113_42
import FastProof113_43
import FastProof113_44
import FastProof113_45
import FastProof113_46
import FastProof113_47
import FastProof113_48
import FastProof113_49
import FastProof113_50
import FastProof113_51
import FastProof113_52
import FastProof113_53
import FastProof113_54
import FastProof113_55

namespace A359009.FastOrder113
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices113 FastTree113
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 113).2=0)
    (H : ∀ i : Int,0<i→i<113→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<113)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 113 a b) :
    special a b c=true∨CutOrSingle 113 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤55 := by omega
  by_cases HB27 : a≤27
  · by_cases HB13 : a≤13
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof113_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof113_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof113_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof113_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof113_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof113_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof113_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof113_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB20 : a≤20
      · by_cases HB16 : a≤16
        · by_cases HB14 : a≤14
          · exact FastProof113_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof113_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof113_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof113_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB23 : a≤23
        · by_cases HB21 : a≤21
          · exact FastProof113_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof113_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof113_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof113_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB41 : a≤41
    · by_cases HB34 : a≤34
      · by_cases HB30 : a≤30
        · by_cases HB28 : a≤28
          · exact FastProof113_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof113_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB32 : a≤32
          · by_cases HB31 : a≤31
            · exact FastProof113_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof113_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB37 : a≤37
        · by_cases HB35 : a≤35
          · exact FastProof113_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof113_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof113_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof113_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB48 : a≤48
      · by_cases HB44 : a≤44
        · by_cases HB42 : a≤42
          · exact FastProof113_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof113_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof113_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof113_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB51 : a≤51
        · by_cases HB49 : a≤49
          · exact FastProof113_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof113_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof113_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof113_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof113_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder113
