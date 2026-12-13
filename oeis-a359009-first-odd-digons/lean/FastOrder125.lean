import FastProof125_1
import FastProof125_2
import FastProof125_3
import FastProof125_4
import FastProof125_5
import FastProof125_6
import FastProof125_7
import FastProof125_8
import FastProof125_9
import FastProof125_10
import FastProof125_11
import FastProof125_12
import FastProof125_13
import FastProof125_14
import FastProof125_15
import FastProof125_16
import FastProof125_17
import FastProof125_18
import FastProof125_19
import FastProof125_20
import FastProof125_21
import FastProof125_22
import FastProof125_23
import FastProof125_24
import FastProof125_25
import FastProof125_26
import FastProof125_27
import FastProof125_28
import FastProof125_29
import FastProof125_30
import FastProof125_31
import FastProof125_32
import FastProof125_33
import FastProof125_34
import FastProof125_35
import FastProof125_36
import FastProof125_37
import FastProof125_38
import FastProof125_39
import FastProof125_40
import FastProof125_41
import FastProof125_42
import FastProof125_43
import FastProof125_44
import FastProof125_45
import FastProof125_46
import FastProof125_47
import FastProof125_48
import FastProof125_49
import FastProof125_50
import FastProof125_51
import FastProof125_52
import FastProof125_53
import FastProof125_54
import FastProof125_55
import FastProof125_56
import FastProof125_57
import FastProof125_58
import FastProof125_59
import FastProof125_60
import FastProof125_61

namespace A359009.FastOrder125
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices125 FastTree125
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 125).2=0)
    (H : ∀ i : Int,0<i→i<125→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<125)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 125 a b) :
    special a b c=true∨CutOrSingle 125 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤61 := by omega
  by_cases HB30 : a≤30
  · by_cases HB15 : a≤15
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof125_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof125_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof125_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof125_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB11 : a≤11
        · by_cases HB9 : a≤9
          · by_cases HB8 : a≤8
            · exact FastProof125_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof125_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof125_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof125_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB22 : a≤22
      · by_cases HB18 : a≤18
        · by_cases HB16 : a≤16
          · exact FastProof125_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof125_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof125_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof125_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB26 : a≤26
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof125_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof125_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · by_cases HB27 : a≤27
            · exact FastProof125_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof125_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB45 : a≤45
    · by_cases HB37 : a≤37
      · by_cases HB33 : a≤33
        · by_cases HB31 : a≤31
          · exact FastProof125_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof125_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof125_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof125_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB41 : a≤41
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof125_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof125_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof125_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof125_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB53 : a≤53
      · by_cases HB49 : a≤49
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof125_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof125_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof125_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof125_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB57 : a≤57
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof125_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof125_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB59 : a≤59
          · by_cases HB58 : a≤58
            · exact FastProof125_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof125_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof125_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder125
