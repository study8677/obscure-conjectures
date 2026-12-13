import FastProof101_1
import FastProof101_2
import FastProof101_3
import FastProof101_4
import FastProof101_5
import FastProof101_6
import FastProof101_7
import FastProof101_8
import FastProof101_9
import FastProof101_10
import FastProof101_11
import FastProof101_12
import FastProof101_13
import FastProof101_14
import FastProof101_15
import FastProof101_16
import FastProof101_17
import FastProof101_18
import FastProof101_19
import FastProof101_20
import FastProof101_21
import FastProof101_22
import FastProof101_23
import FastProof101_24
import FastProof101_25
import FastProof101_26
import FastProof101_27
import FastProof101_28
import FastProof101_29
import FastProof101_30
import FastProof101_31
import FastProof101_32
import FastProof101_33
import FastProof101_34
import FastProof101_35
import FastProof101_36
import FastProof101_37
import FastProof101_38
import FastProof101_39
import FastProof101_40
import FastProof101_41
import FastProof101_42
import FastProof101_43
import FastProof101_44
import FastProof101_45
import FastProof101_46
import FastProof101_47
import FastProof101_48
import FastProof101_49

namespace A359009.FastOrder101
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices101 FastTree101
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 101).2=0)
    (H : ∀ i : Int,0<i→i<101→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<101)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 101 a b) :
    special a b c=true∨CutOrSingle 101 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤49 := by omega
  by_cases HB24 : a≤24
  · by_cases HB12 : a≤12
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof101_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof101_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof101_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof101_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof101_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof101_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · exact FastProof101_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof101_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB18 : a≤18
      · by_cases HB15 : a≤15
        · by_cases HB13 : a≤13
          · exact FastProof101_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof101_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · exact FastProof101_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof101_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · exact FastProof101_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof101_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · exact FastProof101_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof101_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB36 : a≤36
    · by_cases HB30 : a≤30
      · by_cases HB27 : a≤27
        · by_cases HB25 : a≤25
          · exact FastProof101_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof101_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB28 : a≤28
          · exact FastProof101_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof101_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB33 : a≤33
        · by_cases HB31 : a≤31
          · exact FastProof101_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof101_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · exact FastProof101_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof101_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB39 : a≤39
        · by_cases HB37 : a≤37
          · exact FastProof101_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof101_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB40 : a≤40
          · exact FastProof101_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof101_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · exact FastProof101_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof101_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof101_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof101_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof101_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder101
