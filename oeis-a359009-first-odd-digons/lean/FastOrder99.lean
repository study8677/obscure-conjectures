import FastProof99_1
import FastProof99_2
import FastProof99_3
import FastProof99_4
import FastProof99_5
import FastProof99_6
import FastProof99_7
import FastProof99_8
import FastProof99_9
import FastProof99_10
import FastProof99_11
import FastProof99_12
import FastProof99_13
import FastProof99_14
import FastProof99_15
import FastProof99_16
import FastProof99_17
import FastProof99_18
import FastProof99_19
import FastProof99_20
import FastProof99_21
import FastProof99_22
import FastProof99_23
import FastProof99_24
import FastProof99_25
import FastProof99_26
import FastProof99_27
import FastProof99_28
import FastProof99_29
import FastProof99_30
import FastProof99_31
import FastProof99_32
import FastProof99_33
import FastProof99_34
import FastProof99_35
import FastProof99_36
import FastProof99_37
import FastProof99_38
import FastProof99_39
import FastProof99_40
import FastProof99_41
import FastProof99_42
import FastProof99_43
import FastProof99_44
import FastProof99_45
import FastProof99_46
import FastProof99_47
import FastProof99_48

namespace A359009.FastOrder99
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices99 FastTree99
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 99).2=0)
    (H : ∀ i : Int,0<i→i<99→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<99)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 99 a b) :
    special a b c=true∨CutOrSingle 99 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤48 := by omega
  by_cases HB24 : a≤24
  · by_cases HB12 : a≤12
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof99_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof99_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof99_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof99_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof99_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof99_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · exact FastProof99_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof99_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB18 : a≤18
      · by_cases HB15 : a≤15
        · by_cases HB13 : a≤13
          · exact FastProof99_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof99_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · exact FastProof99_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof99_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · exact FastProof99_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof99_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · exact FastProof99_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof99_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB36 : a≤36
    · by_cases HB30 : a≤30
      · by_cases HB27 : a≤27
        · by_cases HB25 : a≤25
          · exact FastProof99_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof99_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · exact FastProof99_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof99_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB33 : a≤33
        · by_cases HB31 : a≤31
          · exact FastProof99_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof99_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · exact FastProof99_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof99_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB39 : a≤39
        · by_cases HB37 : a≤37
          · exact FastProof99_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof99_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · exact FastProof99_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof99_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · exact FastProof99_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof99_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB46 : a≤46
          · exact FastProof99_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof99_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof99_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder99
