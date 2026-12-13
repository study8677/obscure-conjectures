import FastProof117_1
import FastProof117_2
import FastProof117_3
import FastProof117_4
import FastProof117_5
import FastProof117_6
import FastProof117_7
import FastProof117_8
import FastProof117_9
import FastProof117_10
import FastProof117_11
import FastProof117_12
import FastProof117_13
import FastProof117_14
import FastProof117_15
import FastProof117_16
import FastProof117_17
import FastProof117_18
import FastProof117_19
import FastProof117_20
import FastProof117_21
import FastProof117_22
import FastProof117_23
import FastProof117_24
import FastProof117_25
import FastProof117_26
import FastProof117_27
import FastProof117_28
import FastProof117_29
import FastProof117_30
import FastProof117_31
import FastProof117_32
import FastProof117_33
import FastProof117_34
import FastProof117_35
import FastProof117_36
import FastProof117_37
import FastProof117_38
import FastProof117_39
import FastProof117_40
import FastProof117_41
import FastProof117_42
import FastProof117_43
import FastProof117_44
import FastProof117_45
import FastProof117_46
import FastProof117_47
import FastProof117_48
import FastProof117_49
import FastProof117_50
import FastProof117_51
import FastProof117_52
import FastProof117_53
import FastProof117_54
import FastProof117_55
import FastProof117_56
import FastProof117_57

namespace A359009.FastOrder117
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices117 FastTree117
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 117).2=0)
    (H : ∀ i : Int,0<i→i<117→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<117)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 117 a b) :
    special a b c=true∨CutOrSingle 117 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤57 := by omega
  by_cases HB28 : a≤28
  · by_cases HB14 : a≤14
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof117_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof117_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof117_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof117_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB10 : a≤10
        · by_cases HB8 : a≤8
          · exact FastProof117_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof117_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof117_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof117_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB21 : a≤21
      · by_cases HB17 : a≤17
        · by_cases HB15 : a≤15
          · exact FastProof117_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof117_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof117_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof117_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB24 : a≤24
        · by_cases HB22 : a≤22
          · exact FastProof117_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof117_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof117_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof117_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB42 : a≤42
    · by_cases HB35 : a≤35
      · by_cases HB31 : a≤31
        · by_cases HB29 : a≤29
          · exact FastProof117_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof117_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof117_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof117_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB38 : a≤38
        · by_cases HB36 : a≤36
          · exact FastProof117_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof117_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof117_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof117_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB49 : a≤49
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · exact FastProof117_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof117_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof117_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof117_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB53 : a≤53
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof117_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof117_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof117_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof117_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof117_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder117
