import FastProof233_1
import FastProof233_2
import FastProof233_3
import FastProof233_4
import FastProof233_5
import FastProof233_6
import FastProof233_7
import FastProof233_8
import FastProof233_9
import FastProof233_10
import FastProof233_11
import FastProof233_12
import FastProof233_13
import FastProof233_14
import FastProof233_15
import FastProof233_16
import FastProof233_17
import FastProof233_18
import FastProof233_19
import FastProof233_20
import FastProof233_21
import FastProof233_22
import FastProof233_23
import FastProof233_24
import FastProof233_25
import FastProof233_26
import FastProof233_27
import FastProof233_28
import FastProof233_29
import FastProof233_30
import FastProof233_31
import FastProof233_32
import FastProof233_33
import FastProof233_34
import FastProof233_35
import FastProof233_36
import FastProof233_37
import FastProof233_38
import FastProof233_39
import FastProof233_40
import FastProof233_41
import FastProof233_42
import FastProof233_43
import FastProof233_44
import FastProof233_45
import FastProof233_46
import FastProof233_47
import FastProof233_48
import FastProof233_49
import FastProof233_50
import FastProof233_51
import FastProof233_52
import FastProof233_53
import FastProof233_54
import FastProof233_55
import FastProof233_56
import FastProof233_57
import FastProof233_58
import FastProof233_59
import FastProof233_60
import FastProof233_61
import FastProof233_62
import FastProof233_63
import FastProof233_64
import FastProof233_65
import FastProof233_66
import FastProof233_67
import FastProof233_68
import FastProof233_69
import FastProof233_70
import FastProof233_71
import FastProof233_72
import FastProof233_73
import FastProof233_74
import FastProof233_75
import FastProof233_76
import FastProof233_77
import FastProof233_78
import FastProof233_79
import FastProof233_80
import FastProof233_81
import FastProof233_82
import FastProof233_83
import FastProof233_84
import FastProof233_85
import FastProof233_86
import FastProof233_87
import FastProof233_88
import FastProof233_89
import FastProof233_90
import FastProof233_91
import FastProof233_92
import FastProof233_93
import FastProof233_94
import FastProof233_95
import FastProof233_96
import FastProof233_97
import FastProof233_98
import FastProof233_99
import FastProof233_100
import FastProof233_101
import FastProof233_102
import FastProof233_103
import FastProof233_104
import FastProof233_105
import FastProof233_106
import FastProof233_107
import FastProof233_108
import FastProof233_109
import FastProof233_110
import FastProof233_111
import FastProof233_112
import FastProof233_113
import FastProof233_114
import FastProof233_115

namespace A359009.FastOrder233
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices233 FastTree233
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 233).2=0)
    (H : ∀ i : Int,0<i→i<233→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<233)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 233 a b) :
    special a b c=true∨CutOrSingle 233 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤115 := by omega
  by_cases HB57 : a≤57
  · by_cases HB28 : a≤28
    · by_cases HB14 : a≤14
      · by_cases HB7 : a≤7
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof233_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof233_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · by_cases HB4 : a≤4
              · exact FastProof233_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB6 : a≤6
              · exact FastProof233_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · by_cases HB8 : a≤8
            · exact FastProof233_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof233_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · by_cases HB11 : a≤11
              · exact FastProof233_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof233_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB17 : a≤17
          · by_cases HB15 : a≤15
            · exact FastProof233_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof233_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · by_cases HB18 : a≤18
              · exact FastProof233_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof233_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB22 : a≤22
            · exact FastProof233_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof233_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · by_cases HB25 : a≤25
              · exact FastProof233_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof233_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB35 : a≤35
        · by_cases HB31 : a≤31
          · by_cases HB29 : a≤29
            · exact FastProof233_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof233_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · by_cases HB32 : a≤32
              · exact FastProof233_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof233_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof233_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof233_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · by_cases HB39 : a≤39
              · exact FastProof233_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof233_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof233_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof233_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof233_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof233_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB53 : a≤53
          · by_cases HB51 : a≤51
            · by_cases HB50 : a≤50
              · exact FastProof233_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB52 : a≤52
              · exact FastProof233_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB55 : a≤55
            · by_cases HB54 : a≤54
              · exact FastProof233_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB56 : a≤56
              · exact FastProof233_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB86 : a≤86
    · by_cases HB71 : a≤71
      · by_cases HB64 : a≤64
        · by_cases HB60 : a≤60
          · by_cases HB58 : a≤58
            · exact FastProof233_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB59 : a≤59
              · exact FastProof233_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB62 : a≤62
            · by_cases HB61 : a≤61
              · exact FastProof233_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof233_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB67 : a≤67
          · by_cases HB65 : a≤65
            · exact FastProof233_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB66 : a≤66
              · exact FastProof233_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB69 : a≤69
            · by_cases HB68 : a≤68
              · exact FastProof233_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof233_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB78 : a≤78
        · by_cases HB74 : a≤74
          · by_cases HB72 : a≤72
            · exact FastProof233_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB73 : a≤73
              · exact FastProof233_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB76 : a≤76
            · by_cases HB75 : a≤75
              · exact FastProof233_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof233_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB82 : a≤82
          · by_cases HB80 : a≤80
            · by_cases HB79 : a≤79
              · exact FastProof233_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof233_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB84 : a≤84
            · by_cases HB83 : a≤83
              · exact FastProof233_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof233_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB100 : a≤100
      · by_cases HB93 : a≤93
        · by_cases HB89 : a≤89
          · by_cases HB87 : a≤87
            · exact FastProof233_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof233_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB91 : a≤91
            · by_cases HB90 : a≤90
              · exact FastProof233_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof233_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB96 : a≤96
          · by_cases HB94 : a≤94
            · exact FastProof233_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB95 : a≤95
              · exact FastProof233_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB98 : a≤98
            · by_cases HB97 : a≤97
              · exact FastProof233_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB99 : a≤99
              · exact FastProof233_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB107 : a≤107
        · by_cases HB103 : a≤103
          · by_cases HB101 : a≤101
            · exact FastProof233_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB102 : a≤102
              · exact FastProof233_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB105 : a≤105
            · by_cases HB104 : a≤104
              · exact FastProof233_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB106 : a≤106
              · exact FastProof233_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB111 : a≤111
          · by_cases HB109 : a≤109
            · by_cases HB108 : a≤108
              · exact FastProof233_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB110 : a≤110
              · exact FastProof233_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB113 : a≤113
            · by_cases HB112 : a≤112
              · exact FastProof233_112.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_113.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB114 : a≤114
              · exact FastProof233_114.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof233_115.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder233
