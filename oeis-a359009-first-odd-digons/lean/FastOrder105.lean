import FastProof105_1
import FastProof105_2
import FastProof105_3
import FastProof105_4
import FastProof105_5
import FastProof105_6
import FastProof105_7
import FastProof105_8
import FastProof105_9
import FastProof105_10
import FastProof105_11
import FastProof105_12
import FastProof105_13
import FastProof105_14
import FastProof105_15
import FastProof105_16
import FastProof105_17
import FastProof105_18
import FastProof105_19
import FastProof105_20
import FastProof105_21
import FastProof105_22
import FastProof105_23
import FastProof105_24
import FastProof105_25
import FastProof105_26
import FastProof105_27
import FastProof105_28
import FastProof105_29
import FastProof105_30
import FastProof105_31
import FastProof105_32
import FastProof105_33
import FastProof105_34
import FastProof105_35
import FastProof105_36
import FastProof105_37
import FastProof105_38
import FastProof105_39
import FastProof105_40
import FastProof105_41
import FastProof105_42
import FastProof105_43
import FastProof105_44
import FastProof105_45
import FastProof105_46
import FastProof105_47
import FastProof105_48
import FastProof105_49
import FastProof105_50
import FastProof105_51

namespace A359009.FastOrder105
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices105 FastTree105
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 105).2=0)
    (H : ∀ i : Int,0<i→i<105→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<105)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 105 a b) :
    special a b c=true∨CutOrSingle 105 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤51 := by omega
  by_cases HB25 : a≤25
  · by_cases HB12 : a≤12
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof105_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof105_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof105_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof105_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof105_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof105_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · exact FastProof105_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof105_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB18 : a≤18
      · by_cases HB15 : a≤15
        · by_cases HB13 : a≤13
          · exact FastProof105_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof105_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · exact FastProof105_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof105_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · exact FastProof105_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof105_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof105_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof105_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB38 : a≤38
    · by_cases HB31 : a≤31
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · exact FastProof105_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof105_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · exact FastProof105_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof105_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB34 : a≤34
        · by_cases HB32 : a≤32
          · exact FastProof105_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof105_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB36 : a≤36
          · by_cases HB35 : a≤35
            · exact FastProof105_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB37 : a≤37
            · exact FastProof105_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB44 : a≤44
      · by_cases HB41 : a≤41
        · by_cases HB39 : a≤39
          · exact FastProof105_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof105_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB42 : a≤42
          · exact FastProof105_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB43 : a≤43
            · exact FastProof105_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB47 : a≤47
        · by_cases HB45 : a≤45
          · exact FastProof105_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof105_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB49 : a≤49
          · by_cases HB48 : a≤48
            · exact FastProof105_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB50 : a≤50
            · exact FastProof105_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof105_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder105
