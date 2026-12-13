import FastProof153_1
import FastProof153_2
import FastProof153_3
import FastProof153_4
import FastProof153_5
import FastProof153_6
import FastProof153_7
import FastProof153_8
import FastProof153_9
import FastProof153_10
import FastProof153_11
import FastProof153_12
import FastProof153_13
import FastProof153_14
import FastProof153_15
import FastProof153_16
import FastProof153_17
import FastProof153_18
import FastProof153_19
import FastProof153_20
import FastProof153_21
import FastProof153_22
import FastProof153_23
import FastProof153_24
import FastProof153_25
import FastProof153_26
import FastProof153_27
import FastProof153_28
import FastProof153_29
import FastProof153_30
import FastProof153_31
import FastProof153_32
import FastProof153_33
import FastProof153_34
import FastProof153_35
import FastProof153_36
import FastProof153_37
import FastProof153_38
import FastProof153_39
import FastProof153_40
import FastProof153_41
import FastProof153_42
import FastProof153_43
import FastProof153_44
import FastProof153_45
import FastProof153_46
import FastProof153_47
import FastProof153_48
import FastProof153_49
import FastProof153_50
import FastProof153_51
import FastProof153_52
import FastProof153_53
import FastProof153_54
import FastProof153_55
import FastProof153_56
import FastProof153_57
import FastProof153_58
import FastProof153_59
import FastProof153_60
import FastProof153_61
import FastProof153_62
import FastProof153_63
import FastProof153_64
import FastProof153_65
import FastProof153_66
import FastProof153_67
import FastProof153_68
import FastProof153_69
import FastProof153_70
import FastProof153_71
import FastProof153_72
import FastProof153_73
import FastProof153_74
import FastProof153_75

namespace A359009.FastOrder153
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices153 FastTree153
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 153).2=0)
    (H : ∀ i : Int,0<i→i<153→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<153)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 153 a b) :
    special a b c=true∨CutOrSingle 153 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤75 := by omega
  by_cases HB37 : a≤37
  · by_cases HB18 : a≤18
    · by_cases HB9 : a≤9
      · by_cases HB4 : a≤4
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof153_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof153_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB6 : a≤6
          · by_cases HB5 : a≤5
            · exact FastProof153_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB7 : a≤7
            · exact FastProof153_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof153_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB13 : a≤13
        · by_cases HB11 : a≤11
          · by_cases HB10 : a≤10
            · exact FastProof153_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · exact FastProof153_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB15 : a≤15
          · by_cases HB14 : a≤14
            · exact FastProof153_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof153_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof153_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB27 : a≤27
      · by_cases HB22 : a≤22
        · by_cases HB20 : a≤20
          · by_cases HB19 : a≤19
            · exact FastProof153_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB21 : a≤21
            · exact FastProof153_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof153_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof153_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof153_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB32 : a≤32
        · by_cases HB29 : a≤29
          · by_cases HB28 : a≤28
            · exact FastProof153_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB30 : a≤30
            · exact FastProof153_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof153_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB34 : a≤34
          · by_cases HB33 : a≤33
            · exact FastProof153_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB35 : a≤35
            · exact FastProof153_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof153_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB56 : a≤56
    · by_cases HB46 : a≤46
      · by_cases HB41 : a≤41
        · by_cases HB39 : a≤39
          · by_cases HB38 : a≤38
            · exact FastProof153_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof153_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB43 : a≤43
          · by_cases HB42 : a≤42
            · exact FastProof153_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB44 : a≤44
            · exact FastProof153_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof153_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB51 : a≤51
        · by_cases HB48 : a≤48
          · by_cases HB47 : a≤47
            · exact FastProof153_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB49 : a≤49
            · exact FastProof153_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof153_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB52 : a≤52
            · exact FastProof153_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · exact FastProof153_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof153_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB65 : a≤65
      · by_cases HB60 : a≤60
        · by_cases HB58 : a≤58
          · by_cases HB57 : a≤57
            · exact FastProof153_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof153_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB62 : a≤62
          · by_cases HB61 : a≤61
            · exact FastProof153_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · exact FastProof153_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof153_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB70 : a≤70
        · by_cases HB67 : a≤67
          · by_cases HB66 : a≤66
            · exact FastProof153_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · exact FastProof153_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof153_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB72 : a≤72
          · by_cases HB71 : a≤71
            · exact FastProof153_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof153_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · exact FastProof153_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof153_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof153_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder153
