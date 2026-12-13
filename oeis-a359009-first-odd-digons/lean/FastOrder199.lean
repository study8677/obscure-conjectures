import FastProof199_1
import FastProof199_2
import FastProof199_3
import FastProof199_4
import FastProof199_5
import FastProof199_6
import FastProof199_7
import FastProof199_8
import FastProof199_9
import FastProof199_10
import FastProof199_11
import FastProof199_12
import FastProof199_13
import FastProof199_14
import FastProof199_15
import FastProof199_16
import FastProof199_17
import FastProof199_18
import FastProof199_19
import FastProof199_20
import FastProof199_21
import FastProof199_22
import FastProof199_23
import FastProof199_24
import FastProof199_25
import FastProof199_26
import FastProof199_27
import FastProof199_28
import FastProof199_29
import FastProof199_30
import FastProof199_31
import FastProof199_32
import FastProof199_33
import FastProof199_34
import FastProof199_35
import FastProof199_36
import FastProof199_37
import FastProof199_38
import FastProof199_39
import FastProof199_40
import FastProof199_41
import FastProof199_42
import FastProof199_43
import FastProof199_44
import FastProof199_45
import FastProof199_46
import FastProof199_47
import FastProof199_48
import FastProof199_49
import FastProof199_50
import FastProof199_51
import FastProof199_52
import FastProof199_53
import FastProof199_54
import FastProof199_55
import FastProof199_56
import FastProof199_57
import FastProof199_58
import FastProof199_59
import FastProof199_60
import FastProof199_61
import FastProof199_62
import FastProof199_63
import FastProof199_64
import FastProof199_65
import FastProof199_66
import FastProof199_67
import FastProof199_68
import FastProof199_69
import FastProof199_70
import FastProof199_71
import FastProof199_72
import FastProof199_73
import FastProof199_74
import FastProof199_75
import FastProof199_76
import FastProof199_77
import FastProof199_78
import FastProof199_79
import FastProof199_80
import FastProof199_81
import FastProof199_82
import FastProof199_83
import FastProof199_84
import FastProof199_85
import FastProof199_86
import FastProof199_87
import FastProof199_88
import FastProof199_89
import FastProof199_90
import FastProof199_91
import FastProof199_92
import FastProof199_93
import FastProof199_94
import FastProof199_95
import FastProof199_96
import FastProof199_97
import FastProof199_98

namespace A359009.FastOrder199
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices199 FastTree199
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 199).2=0)
    (H : ∀ i : Int,0<i→i<199→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<199)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 199 a b) :
    special a b c=true∨CutOrSingle 199 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤98 := by omega
  by_cases HB49 : a≤49
  · by_cases HB24 : a≤24
    · by_cases HB12 : a≤12
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof199_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof199_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof199_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof199_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof199_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof199_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB10 : a≤10
            · exact FastProof199_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB11 : a≤11
              · exact FastProof199_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB18 : a≤18
        · by_cases HB15 : a≤15
          · by_cases HB13 : a≤13
            · exact FastProof199_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB14 : a≤14
              · exact FastProof199_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB16 : a≤16
            · exact FastProof199_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB17 : a≤17
              · exact FastProof199_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB21 : a≤21
          · by_cases HB19 : a≤19
            · exact FastProof199_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof199_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB22 : a≤22
            · exact FastProof199_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof199_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB36 : a≤36
      · by_cases HB30 : a≤30
        · by_cases HB27 : a≤27
          · by_cases HB25 : a≤25
            · exact FastProof199_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof199_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB28 : a≤28
            · exact FastProof199_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof199_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB33 : a≤33
          · by_cases HB31 : a≤31
            · exact FastProof199_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB32 : a≤32
              · exact FastProof199_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · exact FastProof199_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof199_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB42 : a≤42
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof199_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof199_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · exact FastProof199_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof199_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof199_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof199_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof199_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof199_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB73 : a≤73
    · by_cases HB61 : a≤61
      · by_cases HB55 : a≤55
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof199_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof199_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · exact FastProof199_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof199_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB58 : a≤58
          · by_cases HB56 : a≤56
            · exact FastProof199_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof199_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof199_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof199_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB67 : a≤67
        · by_cases HB64 : a≤64
          · by_cases HB62 : a≤62
            · exact FastProof199_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof199_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB65 : a≤65
            · exact FastProof199_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof199_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB70 : a≤70
          · by_cases HB68 : a≤68
            · exact FastProof199_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof199_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB71 : a≤71
            · exact FastProof199_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof199_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB85 : a≤85
      · by_cases HB79 : a≤79
        · by_cases HB76 : a≤76
          · by_cases HB74 : a≤74
            · exact FastProof199_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof199_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB77 : a≤77
            · exact FastProof199_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof199_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB82 : a≤82
          · by_cases HB80 : a≤80
            · exact FastProof199_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof199_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB83 : a≤83
            · exact FastProof199_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof199_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB91 : a≤91
        · by_cases HB88 : a≤88
          · by_cases HB86 : a≤86
            · exact FastProof199_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof199_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · exact FastProof199_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof199_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB94 : a≤94
          · by_cases HB92 : a≤92
            · exact FastProof199_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof199_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB96 : a≤96
            · by_cases HB95 : a≤95
              · exact FastProof199_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB97 : a≤97
              · exact FastProof199_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof199_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder199
