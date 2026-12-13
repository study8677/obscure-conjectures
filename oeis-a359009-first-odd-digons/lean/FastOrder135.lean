import FastProof135_1
import FastProof135_2
import FastProof135_3
import FastProof135_4
import FastProof135_5
import FastProof135_6
import FastProof135_7
import FastProof135_8
import FastProof135_9
import FastProof135_10
import FastProof135_11
import FastProof135_12
import FastProof135_13
import FastProof135_14
import FastProof135_15
import FastProof135_16
import FastProof135_17
import FastProof135_18
import FastProof135_19
import FastProof135_20
import FastProof135_21
import FastProof135_22
import FastProof135_23
import FastProof135_24
import FastProof135_25
import FastProof135_26
import FastProof135_27
import FastProof135_28
import FastProof135_29
import FastProof135_30
import FastProof135_31
import FastProof135_32
import FastProof135_33
import FastProof135_34
import FastProof135_35
import FastProof135_36
import FastProof135_37
import FastProof135_38
import FastProof135_39
import FastProof135_40
import FastProof135_41
import FastProof135_42
import FastProof135_43
import FastProof135_44
import FastProof135_45
import FastProof135_46
import FastProof135_47
import FastProof135_48
import FastProof135_49
import FastProof135_50
import FastProof135_51
import FastProof135_52
import FastProof135_53
import FastProof135_54
import FastProof135_55
import FastProof135_56
import FastProof135_57
import FastProof135_58
import FastProof135_59
import FastProof135_60
import FastProof135_61
import FastProof135_62
import FastProof135_63
import FastProof135_64
import FastProof135_65
import FastProof135_66

namespace A359009.FastOrder135
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices135 FastTree135
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 135).2=0)
    (H : ∀ i : Int,0<i→i<135→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<135)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 135 a b) :
    special a b c=true∨CutOrSingle 135 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤66 := by omega
  by_cases HB33 : a≤33
  · by_cases HB16 : a≤16
    · by_cases HB8 : a≤8
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof135_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof135_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof135_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof135_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB12 : a≤12
        · by_cases HB10 : a≤10
          · by_cases HB9 : a≤9
            · exact FastProof135_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · exact FastProof135_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB14 : a≤14
          · by_cases HB13 : a≤13
            · exact FastProof135_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB15 : a≤15
            · exact FastProof135_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB24 : a≤24
      · by_cases HB20 : a≤20
        · by_cases HB18 : a≤18
          · by_cases HB17 : a≤17
            · exact FastProof135_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · exact FastProof135_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB22 : a≤22
          · by_cases HB21 : a≤21
            · exact FastProof135_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB23 : a≤23
            · exact FastProof135_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB28 : a≤28
        · by_cases HB26 : a≤26
          · by_cases HB25 : a≤25
            · exact FastProof135_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · exact FastProof135_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB29 : a≤29
            · exact FastProof135_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof135_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof135_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof135_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB49 : a≤49
    · by_cases HB41 : a≤41
      · by_cases HB37 : a≤37
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof135_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof135_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof135_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof135_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB45 : a≤45
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof135_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof135_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB47 : a≤47
          · by_cases HB46 : a≤46
            · exact FastProof135_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · exact FastProof135_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB57 : a≤57
      · by_cases HB53 : a≤53
        · by_cases HB51 : a≤51
          · by_cases HB50 : a≤50
            · exact FastProof135_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB52 : a≤52
            · exact FastProof135_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB55 : a≤55
          · by_cases HB54 : a≤54
            · exact FastProof135_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · exact FastProof135_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB61 : a≤61
        · by_cases HB59 : a≤59
          · by_cases HB58 : a≤58
            · exact FastProof135_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · exact FastProof135_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB63 : a≤63
          · by_cases HB62 : a≤62
            · exact FastProof135_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof135_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof135_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof135_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof135_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder135
