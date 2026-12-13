import FastProof123_1
import FastProof123_2
import FastProof123_3
import FastProof123_4
import FastProof123_5
import FastProof123_6
import FastProof123_7
import FastProof123_8
import FastProof123_9
import FastProof123_10
import FastProof123_11
import FastProof123_12
import FastProof123_13
import FastProof123_14
import FastProof123_15
import FastProof123_16
import FastProof123_17
import FastProof123_18
import FastProof123_19
import FastProof123_20
import FastProof123_21
import FastProof123_22
import FastProof123_23
import FastProof123_24
import FastProof123_25
import FastProof123_26
import FastProof123_27
import FastProof123_28
import FastProof123_29
import FastProof123_30
import FastProof123_31
import FastProof123_32
import FastProof123_33
import FastProof123_34
import FastProof123_35
import FastProof123_36
import FastProof123_37
import FastProof123_38
import FastProof123_39
import FastProof123_40
import FastProof123_41
import FastProof123_42
import FastProof123_43
import FastProof123_44
import FastProof123_45
import FastProof123_46
import FastProof123_47
import FastProof123_48
import FastProof123_49
import FastProof123_50
import FastProof123_51
import FastProof123_52
import FastProof123_53
import FastProof123_54
import FastProof123_55
import FastProof123_56
import FastProof123_57
import FastProof123_58
import FastProof123_59
import FastProof123_60

namespace A359009.FastOrder123
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices123 FastTree123
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 123).2=0)
    (H : ∀ i : Int,0<i→i<123→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<123)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 123 a b) :
    special a b c=true∨CutOrSingle 123 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤60 := by omega
  by_cases HB30 : a≤30
  · by_cases HB15 : a≤15
    · by_cases HB7 : a≤7
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof123_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof123_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB5 : a≤5
          · by_cases HB4 : a≤4
            · exact FastProof123_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB6 : a≤6
            · exact FastProof123_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB11 : a≤11
        · by_cases HB9 : a≤9
          · by_cases HB8 : a≤8
            · exact FastProof123_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof123_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof123_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof123_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB22 : a≤22
      · by_cases HB18 : a≤18
        · by_cases HB16 : a≤16
          · exact FastProof123_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof123_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof123_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof123_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB26 : a≤26
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof123_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof123_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · by_cases HB27 : a≤27
            · exact FastProof123_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof123_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB45 : a≤45
    · by_cases HB37 : a≤37
      · by_cases HB33 : a≤33
        · by_cases HB31 : a≤31
          · exact FastProof123_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof123_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof123_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof123_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB41 : a≤41
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof123_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof123_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof123_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof123_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB52 : a≤52
      · by_cases HB48 : a≤48
        · by_cases HB46 : a≤46
          · exact FastProof123_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof123_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof123_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof123_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB56 : a≤56
        · by_cases HB54 : a≤54
          · by_cases HB53 : a≤53
            · exact FastProof123_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · exact FastProof123_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof123_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof123_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof123_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder123
