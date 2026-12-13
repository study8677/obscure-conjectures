import FastProof121_1
import FastProof121_2
import FastProof121_3
import FastProof121_4
import FastProof121_5
import FastProof121_6
import FastProof121_7
import FastProof121_8
import FastProof121_9
import FastProof121_10
import FastProof121_11
import FastProof121_12
import FastProof121_13
import FastProof121_14
import FastProof121_15
import FastProof121_16
import FastProof121_17
import FastProof121_18
import FastProof121_19
import FastProof121_20
import FastProof121_21
import FastProof121_22
import FastProof121_23
import FastProof121_24
import FastProof121_25
import FastProof121_26
import FastProof121_27
import FastProof121_28
import FastProof121_29
import FastProof121_30
import FastProof121_31
import FastProof121_32
import FastProof121_33
import FastProof121_34
import FastProof121_35
import FastProof121_36
import FastProof121_37
import FastProof121_38
import FastProof121_39
import FastProof121_40
import FastProof121_41
import FastProof121_42
import FastProof121_43
import FastProof121_44
import FastProof121_45
import FastProof121_46
import FastProof121_47
import FastProof121_48
import FastProof121_49
import FastProof121_50
import FastProof121_51
import FastProof121_52
import FastProof121_53
import FastProof121_54
import FastProof121_55
import FastProof121_56
import FastProof121_57
import FastProof121_58
import FastProof121_59

namespace A359009.FastOrder121
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices121 FastTree121
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 121).2=0)
    (H : ∀ i : Int,0<i→i<121→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<121)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 121 a b) :
    special a b c=true∨CutOrSingle 121 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤59 := by omega
  by_cases HB29 : a≤29
  · by_cases HB14 : a≤14
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof121_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof121_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof121_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof121_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB10 : a≤10
        · by_cases HB8 : a≤8
          · exact FastProof121_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof121_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB12 : a≤12
          · by_cases HB11 : a≤11
            · exact FastProof121_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB13 : a≤13
            · exact FastProof121_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB21 : a≤21
      · by_cases HB17 : a≤17
        · by_cases HB15 : a≤15
          · exact FastProof121_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof121_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB18 : a≤18
            · exact FastProof121_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof121_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB25 : a≤25
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof121_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof121_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB27 : a≤27
          · by_cases HB26 : a≤26
            · exact FastProof121_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof121_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB44 : a≤44
    · by_cases HB36 : a≤36
      · by_cases HB32 : a≤32
        · by_cases HB30 : a≤30
          · exact FastProof121_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof121_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof121_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof121_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB40 : a≤40
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof121_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof121_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · by_cases HB41 : a≤41
            · exact FastProof121_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof121_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB51 : a≤51
      · by_cases HB47 : a≤47
        · by_cases HB45 : a≤45
          · exact FastProof121_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof121_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof121_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof121_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB55 : a≤55
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof121_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof121_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof121_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof121_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof121_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder121
