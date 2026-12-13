import FastProof231_1
import FastProof231_2
import FastProof231_3
import FastProof231_4
import FastProof231_5
import FastProof231_6
import FastProof231_7
import FastProof231_8
import FastProof231_9
import FastProof231_10
import FastProof231_11
import FastProof231_12
import FastProof231_13
import FastProof231_14
import FastProof231_15
import FastProof231_16
import FastProof231_17
import FastProof231_18
import FastProof231_19
import FastProof231_20
import FastProof231_21
import FastProof231_22
import FastProof231_23
import FastProof231_24
import FastProof231_25
import FastProof231_26
import FastProof231_27
import FastProof231_28
import FastProof231_29
import FastProof231_30
import FastProof231_31
import FastProof231_32
import FastProof231_33
import FastProof231_34
import FastProof231_35
import FastProof231_36
import FastProof231_37
import FastProof231_38
import FastProof231_39
import FastProof231_40
import FastProof231_41
import FastProof231_42
import FastProof231_43
import FastProof231_44
import FastProof231_45
import FastProof231_46
import FastProof231_47
import FastProof231_48
import FastProof231_49
import FastProof231_50
import FastProof231_51
import FastProof231_52
import FastProof231_53
import FastProof231_54
import FastProof231_55
import FastProof231_56
import FastProof231_57
import FastProof231_58
import FastProof231_59
import FastProof231_60
import FastProof231_61
import FastProof231_62
import FastProof231_63
import FastProof231_64
import FastProof231_65
import FastProof231_66
import FastProof231_67
import FastProof231_68
import FastProof231_69
import FastProof231_70
import FastProof231_71
import FastProof231_72
import FastProof231_73
import FastProof231_74
import FastProof231_75
import FastProof231_76
import FastProof231_77
import FastProof231_78
import FastProof231_79
import FastProof231_80
import FastProof231_81
import FastProof231_82
import FastProof231_83
import FastProof231_84
import FastProof231_85
import FastProof231_86
import FastProof231_87
import FastProof231_88
import FastProof231_89
import FastProof231_90
import FastProof231_91
import FastProof231_92
import FastProof231_93
import FastProof231_94
import FastProof231_95
import FastProof231_96
import FastProof231_97
import FastProof231_98
import FastProof231_99
import FastProof231_100
import FastProof231_101
import FastProof231_102
import FastProof231_103
import FastProof231_104
import FastProof231_105
import FastProof231_106
import FastProof231_107
import FastProof231_108
import FastProof231_109
import FastProof231_110
import FastProof231_111
import FastProof231_112
import FastProof231_113
import FastProof231_114

namespace A359009.FastOrder231
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices231 FastTree231
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 231).2=0)
    (H : ∀ i : Int,0<i→i<231→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<231)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 231 a b) :
    special a b c=true∨CutOrSingle 231 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤114 := by omega
  by_cases HB57 : a≤57
  · by_cases HB28 : a≤28
    · by_cases HB14 : a≤14
      · by_cases HB7 : a≤7
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof231_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof231_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · by_cases HB4 : a≤4
              · exact FastProof231_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB6 : a≤6
              · exact FastProof231_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · by_cases HB8 : a≤8
            · exact FastProof231_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof231_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · by_cases HB11 : a≤11
              · exact FastProof231_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof231_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB17 : a≤17
          · by_cases HB15 : a≤15
            · exact FastProof231_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof231_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · by_cases HB18 : a≤18
              · exact FastProof231_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof231_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB22 : a≤22
            · exact FastProof231_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof231_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · by_cases HB25 : a≤25
              · exact FastProof231_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof231_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB35 : a≤35
        · by_cases HB31 : a≤31
          · by_cases HB29 : a≤29
            · exact FastProof231_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof231_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · by_cases HB32 : a≤32
              · exact FastProof231_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof231_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof231_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof231_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · by_cases HB39 : a≤39
              · exact FastProof231_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof231_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof231_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof231_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof231_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof231_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · by_cases HB50 : a≤50
              · exact FastProof231_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof231_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · by_cases HB54 : a≤54
              · exact FastProof231_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof231_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB85 : a≤85
    · by_cases HB71 : a≤71
      · by_cases HB64 : a≤64
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof231_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof231_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · by_cases HB61 : a≤61
              · exact FastProof231_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof231_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB67 : a≤67
          · by_cases HB65 : a≤65
            · exact FastProof231_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof231_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · by_cases HB68 : a≤68
              · exact FastProof231_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof231_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB78 : a≤78
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof231_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof231_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · by_cases HB75 : a≤75
              · exact FastProof231_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof231_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB81 : a≤81
          · by_cases HB79 : a≤79
            · exact FastProof231_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB80 : a≤80
              · exact FastProof231_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB83 : a≤83
            · by_cases HB82 : a≤82
              · exact FastProof231_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof231_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB99 : a≤99
      · by_cases HB92 : a≤92
        · by_cases HB88 : a≤88
          · by_cases HB86 : a≤86
            · exact FastProof231_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB87 : a≤87
              · exact FastProof231_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB90 : a≤90
            · by_cases HB89 : a≤89
              · exact FastProof231_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB91 : a≤91
              · exact FastProof231_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB95 : a≤95
          · by_cases HB93 : a≤93
            · exact FastProof231_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB94 : a≤94
              · exact FastProof231_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB97 : a≤97
            · by_cases HB96 : a≤96
              · exact FastProof231_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB98 : a≤98
              · exact FastProof231_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB106 : a≤106
        · by_cases HB102 : a≤102
          · by_cases HB100 : a≤100
            · exact FastProof231_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB101 : a≤101
              · exact FastProof231_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB104 : a≤104
            · by_cases HB103 : a≤103
              · exact FastProof231_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB105 : a≤105
              · exact FastProof231_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB110 : a≤110
          · by_cases HB108 : a≤108
            · by_cases HB107 : a≤107
              · exact FastProof231_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB109 : a≤109
              · exact FastProof231_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB112 : a≤112
            · by_cases HB111 : a≤111
              · exact FastProof231_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_112.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB113 : a≤113
              · exact FastProof231_113.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof231_114.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder231
