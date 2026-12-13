import FastProof103_1
import FastProof103_2
import FastProof103_3
import FastProof103_4
import FastProof103_5
import FastProof103_6
import FastProof103_7
import FastProof103_8
import FastProof103_9
import FastProof103_10
import FastProof103_11
import FastProof103_12
import FastProof103_13
import FastProof103_14
import FastProof103_15
import FastProof103_16
import FastProof103_17
import FastProof103_18
import FastProof103_19
import FastProof103_20
import FastProof103_21
import FastProof103_22
import FastProof103_23
import FastProof103_24
import FastProof103_25
import FastProof103_26
import FastProof103_27
import FastProof103_28
import FastProof103_29
import FastProof103_30
import FastProof103_31
import FastProof103_32
import FastProof103_33
import FastProof103_34
import FastProof103_35
import FastProof103_36
import FastProof103_37
import FastProof103_38
import FastProof103_39
import FastProof103_40
import FastProof103_41
import FastProof103_42
import FastProof103_43
import FastProof103_44
import FastProof103_45
import FastProof103_46
import FastProof103_47
import FastProof103_48
import FastProof103_49
import FastProof103_50

namespace A359009.FastOrder103
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices103 FastTree103
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 103).2=0)
    (H : ∀ i : Int,0<i→i<103→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<103)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 103 a b) :
    special a b c=true∨CutOrSingle 103 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤50 := by omega
  by_cases HB25 : a≤25
  · by_cases HB12 : a≤12
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof103_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof103_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof103_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof103_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof103_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof103_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · exact FastProof103_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof103_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB18 : a≤18
      · by_cases HB15 : a≤15
        · by_cases HB13 : a≤13
          · exact FastProof103_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof103_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB16 : a≤16
          · exact FastProof103_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB17 : a≤17
            · exact FastProof103_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB19 : a≤19
          · exact FastProof103_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof103_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB22 : a≤22
            · exact FastProof103_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB24 : a≤24
            · exact FastProof103_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB37 : a≤37
    · by_cases HB31 : a≤31
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · exact FastProof103_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof103_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB29 : a≤29
          · exact FastProof103_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof103_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB34 : a≤34
        · by_cases HB32 : a≤32
          · exact FastProof103_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · exact FastProof103_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB35 : a≤35
          · exact FastProof103_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof103_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB43 : a≤43
      · by_cases HB40 : a≤40
        · by_cases HB38 : a≤38
          · exact FastProof103_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof103_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · exact FastProof103_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof103_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB46 : a≤46
        · by_cases HB44 : a≤44
          · exact FastProof103_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB45 : a≤45
            · exact FastProof103_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof103_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof103_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof103_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder103
