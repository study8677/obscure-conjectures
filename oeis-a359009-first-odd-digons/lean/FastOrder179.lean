import FastProof179_1
import FastProof179_2
import FastProof179_3
import FastProof179_4
import FastProof179_5
import FastProof179_6
import FastProof179_7
import FastProof179_8
import FastProof179_9
import FastProof179_10
import FastProof179_11
import FastProof179_12
import FastProof179_13
import FastProof179_14
import FastProof179_15
import FastProof179_16
import FastProof179_17
import FastProof179_18
import FastProof179_19
import FastProof179_20
import FastProof179_21
import FastProof179_22
import FastProof179_23
import FastProof179_24
import FastProof179_25
import FastProof179_26
import FastProof179_27
import FastProof179_28
import FastProof179_29
import FastProof179_30
import FastProof179_31
import FastProof179_32
import FastProof179_33
import FastProof179_34
import FastProof179_35
import FastProof179_36
import FastProof179_37
import FastProof179_38
import FastProof179_39
import FastProof179_40
import FastProof179_41
import FastProof179_42
import FastProof179_43
import FastProof179_44
import FastProof179_45
import FastProof179_46
import FastProof179_47
import FastProof179_48
import FastProof179_49
import FastProof179_50
import FastProof179_51
import FastProof179_52
import FastProof179_53
import FastProof179_54
import FastProof179_55
import FastProof179_56
import FastProof179_57
import FastProof179_58
import FastProof179_59
import FastProof179_60
import FastProof179_61
import FastProof179_62
import FastProof179_63
import FastProof179_64
import FastProof179_65
import FastProof179_66
import FastProof179_67
import FastProof179_68
import FastProof179_69
import FastProof179_70
import FastProof179_71
import FastProof179_72
import FastProof179_73
import FastProof179_74
import FastProof179_75
import FastProof179_76
import FastProof179_77
import FastProof179_78
import FastProof179_79
import FastProof179_80
import FastProof179_81
import FastProof179_82
import FastProof179_83
import FastProof179_84
import FastProof179_85
import FastProof179_86
import FastProof179_87
import FastProof179_88

namespace A359009.FastOrder179
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices179 FastTree179
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 179).2=0)
    (H : ∀ i : Int,0<i→i<179→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<179)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 179 a b) :
    special a b c=true∨CutOrSingle 179 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤88 := by omega
  by_cases HB44 : a≤44
  · by_cases HB22 : a≤22
    · by_cases HB11 : a≤11
      · by_cases HB5 : a≤5
        · by_cases HB2 : a≤2
          · by_cases HB1 : a≤1
            · exact FastProof179_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB3 : a≤3
            · exact FastProof179_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB4 : a≤4
              · exact FastProof179_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB8 : a≤8
          · by_cases HB6 : a≤6
            · exact FastProof179_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB7 : a≤7
              · exact FastProof179_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB9 : a≤9
            · exact FastProof179_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB10 : a≤10
              · exact FastProof179_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB16 : a≤16
        · by_cases HB13 : a≤13
          · by_cases HB12 : a≤12
            · exact FastProof179_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB14 : a≤14
            · exact FastProof179_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof179_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB19 : a≤19
          · by_cases HB17 : a≤17
            · exact FastProof179_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB18 : a≤18
              · exact FastProof179_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB20 : a≤20
            · exact FastProof179_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB21 : a≤21
              · exact FastProof179_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB33 : a≤33
      · by_cases HB27 : a≤27
        · by_cases HB24 : a≤24
          · by_cases HB23 : a≤23
            · exact FastProof179_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · exact FastProof179_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof179_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof179_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof179_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB31 : a≤31
            · exact FastProof179_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof179_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB38 : a≤38
        · by_cases HB35 : a≤35
          · by_cases HB34 : a≤34
            · exact FastProof179_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB36 : a≤36
            · exact FastProof179_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof179_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB41 : a≤41
          · by_cases HB39 : a≤39
            · exact FastProof179_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof179_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB42 : a≤42
            · exact FastProof179_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof179_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB66 : a≤66
    · by_cases HB55 : a≤55
      · by_cases HB49 : a≤49
        · by_cases HB46 : a≤46
          · by_cases HB45 : a≤45
            · exact FastProof179_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · exact FastProof179_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof179_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof179_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof179_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof179_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof179_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB60 : a≤60
        · by_cases HB57 : a≤57
          · by_cases HB56 : a≤56
            · exact FastProof179_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB58 : a≤58
            · exact FastProof179_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof179_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB63 : a≤63
          · by_cases HB61 : a≤61
            · exact FastProof179_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof179_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB64 : a≤64
            · exact FastProof179_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof179_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB77 : a≤77
      · by_cases HB71 : a≤71
        · by_cases HB68 : a≤68
          · by_cases HB67 : a≤67
            · exact FastProof179_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · exact FastProof179_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof179_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof179_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof179_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · exact FastProof179_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof179_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB82 : a≤82
        · by_cases HB79 : a≤79
          · by_cases HB78 : a≤78
            · exact FastProof179_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · exact FastProof179_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB80 : a≤80
            · exact FastProof179_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof179_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB85 : a≤85
          · by_cases HB83 : a≤83
            · exact FastProof179_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof179_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB86 : a≤86
            · exact FastProof179_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof179_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof179_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder179
