import FastProof115_1
import FastProof115_2
import FastProof115_3
import FastProof115_4
import FastProof115_5
import FastProof115_6
import FastProof115_7
import FastProof115_8
import FastProof115_9
import FastProof115_10
import FastProof115_11
import FastProof115_12
import FastProof115_13
import FastProof115_14
import FastProof115_15
import FastProof115_16
import FastProof115_17
import FastProof115_18
import FastProof115_19
import FastProof115_20
import FastProof115_21
import FastProof115_22
import FastProof115_23
import FastProof115_24
import FastProof115_25
import FastProof115_26
import FastProof115_27
import FastProof115_28
import FastProof115_29
import FastProof115_30
import FastProof115_31
import FastProof115_32
import FastProof115_33
import FastProof115_34
import FastProof115_35
import FastProof115_36
import FastProof115_37
import FastProof115_38
import FastProof115_39
import FastProof115_40
import FastProof115_41
import FastProof115_42
import FastProof115_43
import FastProof115_44
import FastProof115_45
import FastProof115_46
import FastProof115_47
import FastProof115_48
import FastProof115_49
import FastProof115_50
import FastProof115_51
import FastProof115_52
import FastProof115_53
import FastProof115_54
import FastProof115_55
import FastProof115_56

namespace A359009.FastOrder115
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices115 FastTree115
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 115).2=0)
    (H : ∀ i : Int,0<i→i<115→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<115)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 115 a b) :
    special a b c=true∨CutOrSingle 115 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤56 := by omega
  by_cases HB28 : a≤28
  · by_cases HB14 : a≤14
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof115_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof115_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof115_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof115_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB10 : a≤10
        · by_cases HB8 : a≤8
          · exact FastProof115_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof115_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof115_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof115_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB21 : a≤21
      · by_cases HB17 : a≤17
        · by_cases HB15 : a≤15
          · exact FastProof115_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof115_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof115_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof115_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB24 : a≤24
        · by_cases HB22 : a≤22
          · exact FastProof115_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof115_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof115_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof115_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB42 : a≤42
    · by_cases HB35 : a≤35
      · by_cases HB31 : a≤31
        · by_cases HB29 : a≤29
          · exact FastProof115_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof115_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB32 : a≤32
            · exact FastProof115_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof115_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB38 : a≤38
        · by_cases HB36 : a≤36
          · exact FastProof115_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof115_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · by_cases HB39 : a≤39
            · exact FastProof115_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof115_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB49 : a≤49
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · exact FastProof115_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof115_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof115_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof115_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB52 : a≤52
        · by_cases HB50 : a≤50
          · exact FastProof115_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof115_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof115_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof115_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof115_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder115
