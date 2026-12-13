import FastProof109_1
import FastProof109_2
import FastProof109_3
import FastProof109_4
import FastProof109_5
import FastProof109_6
import FastProof109_7
import FastProof109_8
import FastProof109_9
import FastProof109_10
import FastProof109_11
import FastProof109_12
import FastProof109_13
import FastProof109_14
import FastProof109_15
import FastProof109_16
import FastProof109_17
import FastProof109_18
import FastProof109_19
import FastProof109_20
import FastProof109_21
import FastProof109_22
import FastProof109_23
import FastProof109_24
import FastProof109_25
import FastProof109_26
import FastProof109_27
import FastProof109_28
import FastProof109_29
import FastProof109_30
import FastProof109_31
import FastProof109_32
import FastProof109_33
import FastProof109_34
import FastProof109_35
import FastProof109_36
import FastProof109_37
import FastProof109_38
import FastProof109_39
import FastProof109_40
import FastProof109_41
import FastProof109_42
import FastProof109_43
import FastProof109_44
import FastProof109_45
import FastProof109_46
import FastProof109_47
import FastProof109_48
import FastProof109_49
import FastProof109_50
import FastProof109_51
import FastProof109_52
import FastProof109_53

namespace A359009.FastOrder109
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices109 FastTree109
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 109).2=0)
    (H : ∀ i : Int,0<i→i<109→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<109)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 109 a b) :
    special a b c=true∨CutOrSingle 109 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤53 := by omega
  by_cases HB26 : a≤26
  · by_cases HB13 : a≤13
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof109_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof109_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof109_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof109_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof109_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof109_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof109_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof109_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB19 : a≤19
      · by_cases HB16 : a≤16
        · by_cases HB14 : a≤14
          · exact FastProof109_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof109_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB17 : a≤17
          · exact FastProof109_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof109_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · exact FastProof109_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof109_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof109_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof109_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB39 : a≤39
    · by_cases HB32 : a≤32
      · by_cases HB29 : a≤29
        · by_cases HB27 : a≤27
          · exact FastProof109_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof109_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · exact FastProof109_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof109_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB35 : a≤35
        · by_cases HB33 : a≤33
          · exact FastProof109_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof109_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof109_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof109_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB46 : a≤46
      · by_cases HB42 : a≤42
        · by_cases HB40 : a≤40
          · exact FastProof109_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof109_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB44 : a≤44
          · by_cases HB43 : a≤43
            · exact FastProof109_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof109_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB47 : a≤47
          · exact FastProof109_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof109_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof109_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof109_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof109_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder109
