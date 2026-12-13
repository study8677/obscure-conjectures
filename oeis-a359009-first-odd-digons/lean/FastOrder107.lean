import FastProof107_1
import FastProof107_2
import FastProof107_3
import FastProof107_4
import FastProof107_5
import FastProof107_6
import FastProof107_7
import FastProof107_8
import FastProof107_9
import FastProof107_10
import FastProof107_11
import FastProof107_12
import FastProof107_13
import FastProof107_14
import FastProof107_15
import FastProof107_16
import FastProof107_17
import FastProof107_18
import FastProof107_19
import FastProof107_20
import FastProof107_21
import FastProof107_22
import FastProof107_23
import FastProof107_24
import FastProof107_25
import FastProof107_26
import FastProof107_27
import FastProof107_28
import FastProof107_29
import FastProof107_30
import FastProof107_31
import FastProof107_32
import FastProof107_33
import FastProof107_34
import FastProof107_35
import FastProof107_36
import FastProof107_37
import FastProof107_38
import FastProof107_39
import FastProof107_40
import FastProof107_41
import FastProof107_42
import FastProof107_43
import FastProof107_44
import FastProof107_45
import FastProof107_46
import FastProof107_47
import FastProof107_48
import FastProof107_49
import FastProof107_50
import FastProof107_51
import FastProof107_52

namespace A359009.FastOrder107
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices107 FastTree107
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 107).2=0)
    (H : ∀ i : Int,0<i→i<107→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<107)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 107 a b) :
    special a b c=true∨CutOrSingle 107 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤52 := by omega
  by_cases HB26 : a≤26
  · by_cases HB13 : a≤13
    · by_cases HB6 : a≤6
      · by_cases HB3 : a≤3
        · by_cases HB1 : a≤1
          · exact FastProof107_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB2 : a≤2
            · exact FastProof107_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB4 : a≤4
          · exact FastProof107_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · exact FastProof107_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB9 : a≤9
        · by_cases HB7 : a≤7
          · exact FastProof107_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB8 : a≤8
            · exact FastProof107_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof107_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof107_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB19 : a≤19
      · by_cases HB16 : a≤16
        · by_cases HB14 : a≤14
          · exact FastProof107_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof107_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB17 : a≤17
          · exact FastProof107_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · exact FastProof107_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · exact FastProof107_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof107_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof107_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof107_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB39 : a≤39
    · by_cases HB32 : a≤32
      · by_cases HB29 : a≤29
        · by_cases HB27 : a≤27
          · exact FastProof107_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof107_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · exact FastProof107_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof107_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB35 : a≤35
        · by_cases HB33 : a≤33
          · exact FastProof107_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof107_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB36 : a≤36
            · exact FastProof107_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB38 : a≤38
            · exact FastProof107_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB45 : a≤45
      · by_cases HB42 : a≤42
        · by_cases HB40 : a≤40
          · exact FastProof107_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · exact FastProof107_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · exact FastProof107_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof107_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB48 : a≤48
        · by_cases HB46 : a≤46
          · exact FastProof107_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof107_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB50 : a≤50
          · by_cases HB49 : a≤49
            · exact FastProof107_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB51 : a≤51
            · exact FastProof107_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof107_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder107
