import FastProof111_1
import FastProof111_2
import FastProof111_3
import FastProof111_4
import FastProof111_5
import FastProof111_6
import FastProof111_7
import FastProof111_8
import FastProof111_9
import FastProof111_10
import FastProof111_11
import FastProof111_12
import FastProof111_13
import FastProof111_14
import FastProof111_15
import FastProof111_16
import FastProof111_17
import FastProof111_18
import FastProof111_19
import FastProof111_20
import FastProof111_21
import FastProof111_22
import FastProof111_23
import FastProof111_24
import FastProof111_25
import FastProof111_26
import FastProof111_27
import FastProof111_28
import FastProof111_29
import FastProof111_30
import FastProof111_31
import FastProof111_32
import FastProof111_33
import FastProof111_34
import FastProof111_35
import FastProof111_36
import FastProof111_37
import FastProof111_38
import FastProof111_39
import FastProof111_40
import FastProof111_41
import FastProof111_42
import FastProof111_43
import FastProof111_44
import FastProof111_45
import FastProof111_46
import FastProof111_47
import FastProof111_48
import FastProof111_49
import FastProof111_50
import FastProof111_51
import FastProof111_52
import FastProof111_53
import FastProof111_54

namespace A359009.FastOrder111
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices111 FastTree111
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 111).2=0)
    (H : ∀ i : Int,0<i→i<111→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<111)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 111 a b) :
    special a b c=true∨CutOrSingle 111 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤54 := by omega
  by_cases HB27 : a≤27
  · by_cases HB13 : a≤13
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof111_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof111_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof111_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof111_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof111_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof111_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof111_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof111_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB20 : a≤20
      · by_cases HB16 : a≤16
        · by_cases HB14 : a≤14
          · exact FastProof111_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof111_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof111_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof111_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB23 : a≤23
        · by_cases HB21 : a≤21
          · exact FastProof111_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof111_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · by_cases HB24 : a≤24
            · exact FastProof111_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · exact FastProof111_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB40 : a≤40
    · by_cases HB33 : a≤33
      · by_cases HB30 : a≤30
        · by_cases HB28 : a≤28
          · exact FastProof111_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB29 : a≤29
            · exact FastProof111_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB31 : a≤31
          · exact FastProof111_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · exact FastProof111_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB36 : a≤36
        · by_cases HB34 : a≤34
          · exact FastProof111_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof111_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB37 : a≤37
            · exact FastProof111_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · exact FastProof111_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB47 : a≤47
      · by_cases HB43 : a≤43
        · by_cases HB41 : a≤41
          · exact FastProof111_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof111_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB44 : a≤44
            · exact FastProof111_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · exact FastProof111_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB50 : a≤50
        · by_cases HB48 : a≤48
          · exact FastProof111_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof111_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB51 : a≤51
            · exact FastProof111_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof111_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof111_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder111
