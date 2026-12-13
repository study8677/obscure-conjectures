import FastProof235_1
import FastProof235_2
import FastProof235_3
import FastProof235_4
import FastProof235_5
import FastProof235_6
import FastProof235_7
import FastProof235_8
import FastProof235_9
import FastProof235_10
import FastProof235_11
import FastProof235_12
import FastProof235_13
import FastProof235_14
import FastProof235_15
import FastProof235_16
import FastProof235_17
import FastProof235_18
import FastProof235_19
import FastProof235_20
import FastProof235_21
import FastProof235_22
import FastProof235_23
import FastProof235_24
import FastProof235_25
import FastProof235_26
import FastProof235_27
import FastProof235_28
import FastProof235_29
import FastProof235_30
import FastProof235_31
import FastProof235_32
import FastProof235_33
import FastProof235_34
import FastProof235_35
import FastProof235_36
import FastProof235_37
import FastProof235_38
import FastProof235_39
import FastProof235_40
import FastProof235_41
import FastProof235_42
import FastProof235_43
import FastProof235_44
import FastProof235_45
import FastProof235_46
import FastProof235_47
import FastProof235_48
import FastProof235_49
import FastProof235_50
import FastProof235_51
import FastProof235_52
import FastProof235_53
import FastProof235_54
import FastProof235_55
import FastProof235_56
import FastProof235_57
import FastProof235_58
import FastProof235_59
import FastProof235_60
import FastProof235_61
import FastProof235_62
import FastProof235_63
import FastProof235_64
import FastProof235_65
import FastProof235_66
import FastProof235_67
import FastProof235_68
import FastProof235_69
import FastProof235_70
import FastProof235_71
import FastProof235_72
import FastProof235_73
import FastProof235_74
import FastProof235_75
import FastProof235_76
import FastProof235_77
import FastProof235_78
import FastProof235_79
import FastProof235_80
import FastProof235_81
import FastProof235_82
import FastProof235_83
import FastProof235_84
import FastProof235_85
import FastProof235_86
import FastProof235_87
import FastProof235_88
import FastProof235_89
import FastProof235_90
import FastProof235_91
import FastProof235_92
import FastProof235_93
import FastProof235_94
import FastProof235_95
import FastProof235_96
import FastProof235_97
import FastProof235_98
import FastProof235_99
import FastProof235_100
import FastProof235_101
import FastProof235_102
import FastProof235_103
import FastProof235_104
import FastProof235_105
import FastProof235_106
import FastProof235_107
import FastProof235_108
import FastProof235_109
import FastProof235_110
import FastProof235_111
import FastProof235_112
import FastProof235_113
import FastProof235_114
import FastProof235_115
import FastProof235_116

namespace A359009.FastOrder235
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices235 FastTree235
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 235).2=0)
    (H : ∀ i : Int,0<i→i<235→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<235)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 235 a b) :
    special a b c=true∨CutOrSingle 235 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤116 := by omega
  by_cases HB58 : a≤58
  · by_cases HB29 : a≤29
    · by_cases HB14 : a≤14
      · by_cases HB7 : a≤7
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof235_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof235_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · by_cases HB4 : a≤4
              · exact FastProof235_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB6 : a≤6
              · exact FastProof235_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · by_cases HB8 : a≤8
            · exact FastProof235_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof235_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · by_cases HB11 : a≤11
              · exact FastProof235_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof235_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB17 : a≤17
          · by_cases HB15 : a≤15
            · exact FastProof235_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof235_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · by_cases HB18 : a≤18
              · exact FastProof235_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof235_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB25 : a≤25
          · by_cases HB23 : a≤23
            · by_cases HB22 : a≤22
              · exact FastProof235_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB24 : a≤24
              · exact FastProof235_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB27 : a≤27
            · by_cases HB26 : a≤26
              · exact FastProof235_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB28 : a≤28
              · exact FastProof235_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB43 : a≤43
      · by_cases HB36 : a≤36
        · by_cases HB32 : a≤32
          · by_cases HB30 : a≤30
            · exact FastProof235_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB31 : a≤31
              · exact FastProof235_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB34 : a≤34
            · by_cases HB33 : a≤33
              · exact FastProof235_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB35 : a≤35
              · exact FastProof235_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB39 : a≤39
          · by_cases HB37 : a≤37
            · exact FastProof235_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB38 : a≤38
              · exact FastProof235_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB41 : a≤41
            · by_cases HB40 : a≤40
              · exact FastProof235_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB42 : a≤42
              · exact FastProof235_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB50 : a≤50
        · by_cases HB46 : a≤46
          · by_cases HB44 : a≤44
            · exact FastProof235_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB45 : a≤45
              · exact FastProof235_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB48 : a≤48
            · by_cases HB47 : a≤47
              · exact FastProof235_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB49 : a≤49
              · exact FastProof235_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB54 : a≤54
          · by_cases HB52 : a≤52
            · by_cases HB51 : a≤51
              · exact FastProof235_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB53 : a≤53
              · exact FastProof235_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB56 : a≤56
            · by_cases HB55 : a≤55
              · exact FastProof235_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof235_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB87 : a≤87
    · by_cases HB72 : a≤72
      · by_cases HB65 : a≤65
        · by_cases HB61 : a≤61
          · by_cases HB59 : a≤59
            · exact FastProof235_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof235_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB63 : a≤63
            · by_cases HB62 : a≤62
              · exact FastProof235_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof235_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB68 : a≤68
          · by_cases HB66 : a≤66
            · exact FastProof235_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof235_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB70 : a≤70
            · by_cases HB69 : a≤69
              · exact FastProof235_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof235_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB79 : a≤79
        · by_cases HB75 : a≤75
          · by_cases HB73 : a≤73
            · exact FastProof235_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof235_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB77 : a≤77
            · by_cases HB76 : a≤76
              · exact FastProof235_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof235_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB83 : a≤83
          · by_cases HB81 : a≤81
            · by_cases HB80 : a≤80
              · exact FastProof235_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof235_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB85 : a≤85
            · by_cases HB84 : a≤84
              · exact FastProof235_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof235_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB101 : a≤101
      · by_cases HB94 : a≤94
        · by_cases HB90 : a≤90
          · by_cases HB88 : a≤88
            · exact FastProof235_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof235_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB92 : a≤92
            · by_cases HB91 : a≤91
              · exact FastProof235_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof235_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB97 : a≤97
          · by_cases HB95 : a≤95
            · exact FastProof235_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof235_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB99 : a≤99
            · by_cases HB98 : a≤98
              · exact FastProof235_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof235_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB108 : a≤108
        · by_cases HB104 : a≤104
          · by_cases HB102 : a≤102
            · exact FastProof235_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB103 : a≤103
              · exact FastProof235_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB106 : a≤106
            · by_cases HB105 : a≤105
              · exact FastProof235_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB107 : a≤107
              · exact FastProof235_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB112 : a≤112
          · by_cases HB110 : a≤110
            · by_cases HB109 : a≤109
              · exact FastProof235_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB111 : a≤111
              · exact FastProof235_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_112.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB114 : a≤114
            · by_cases HB113 : a≤113
              · exact FastProof235_113.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_114.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB115 : a≤115
              · exact FastProof235_115.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof235_116.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder235
