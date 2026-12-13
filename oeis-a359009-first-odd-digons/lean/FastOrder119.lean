import FastProof119_1
import FastProof119_2
import FastProof119_3
import FastProof119_4
import FastProof119_5
import FastProof119_6
import FastProof119_7
import FastProof119_8
import FastProof119_9
import FastProof119_10
import FastProof119_11
import FastProof119_12
import FastProof119_13
import FastProof119_14
import FastProof119_15
import FastProof119_16
import FastProof119_17
import FastProof119_18
import FastProof119_19
import FastProof119_20
import FastProof119_21
import FastProof119_22
import FastProof119_23
import FastProof119_24
import FastProof119_25
import FastProof119_26
import FastProof119_27
import FastProof119_28
import FastProof119_29
import FastProof119_30
import FastProof119_31
import FastProof119_32
import FastProof119_33
import FastProof119_34
import FastProof119_35
import FastProof119_36
import FastProof119_37
import FastProof119_38
import FastProof119_39
import FastProof119_40
import FastProof119_41
import FastProof119_42
import FastProof119_43
import FastProof119_44
import FastProof119_45
import FastProof119_46
import FastProof119_47
import FastProof119_48
import FastProof119_49
import FastProof119_50
import FastProof119_51
import FastProof119_52
import FastProof119_53
import FastProof119_54
import FastProof119_55
import FastProof119_56
import FastProof119_57
import FastProof119_58

namespace A359009.FastOrder119
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices119 FastTree119
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 119).2=0)
    (H : ∀ i : Int,0<i→i<119→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<119)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 119 a b) :
    special a b c=true∨CutOrSingle 119 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤58 := by omega
  by_cases HB29 : a≤29
  · by_cases HB14 : a≤14
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof119_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof119_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof119_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof119_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB10 : a≤10
        · by_cases HB8 : a≤8
          · exact FastProof119_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof119_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof119_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof119_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB21 : a≤21
      · by_cases HB17 : a≤17
        · by_cases HB15 : a≤15
          · exact FastProof119_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof119_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof119_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof119_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB25 : a≤25
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof119_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof119_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB27 : a≤27
          · by_cases HB26 : a≤26
            · exact FastProof119_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof119_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB43 : a≤43
    · by_cases HB36 : a≤36
      · by_cases HB32 : a≤32
        · by_cases HB30 : a≤30
          · exact FastProof119_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof119_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof119_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof119_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB39 : a≤39
        · by_cases HB37 : a≤37
          · exact FastProof119_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof119_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · by_cases HB40 : a≤40
            · exact FastProof119_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof119_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB50 : a≤50
      · by_cases HB46 : a≤46
        · by_cases HB44 : a≤44
          · exact FastProof119_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof119_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof119_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof119_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB54 : a≤54
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof119_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof119_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB56 : a≤56
          · by_cases HB55 : a≤55
            · exact FastProof119_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB57 : a≤57
            · exact FastProof119_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof119_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder119
