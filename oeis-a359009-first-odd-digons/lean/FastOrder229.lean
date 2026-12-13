import FastProof229_1
import FastProof229_2
import FastProof229_3
import FastProof229_4
import FastProof229_5
import FastProof229_6
import FastProof229_7
import FastProof229_8
import FastProof229_9
import FastProof229_10
import FastProof229_11
import FastProof229_12
import FastProof229_13
import FastProof229_14
import FastProof229_15
import FastProof229_16
import FastProof229_17
import FastProof229_18
import FastProof229_19
import FastProof229_20
import FastProof229_21
import FastProof229_22
import FastProof229_23
import FastProof229_24
import FastProof229_25
import FastProof229_26
import FastProof229_27
import FastProof229_28
import FastProof229_29
import FastProof229_30
import FastProof229_31
import FastProof229_32
import FastProof229_33
import FastProof229_34
import FastProof229_35
import FastProof229_36
import FastProof229_37
import FastProof229_38
import FastProof229_39
import FastProof229_40
import FastProof229_41
import FastProof229_42
import FastProof229_43
import FastProof229_44
import FastProof229_45
import FastProof229_46
import FastProof229_47
import FastProof229_48
import FastProof229_49
import FastProof229_50
import FastProof229_51
import FastProof229_52
import FastProof229_53
import FastProof229_54
import FastProof229_55
import FastProof229_56
import FastProof229_57
import FastProof229_58
import FastProof229_59
import FastProof229_60
import FastProof229_61
import FastProof229_62
import FastProof229_63
import FastProof229_64
import FastProof229_65
import FastProof229_66
import FastProof229_67
import FastProof229_68
import FastProof229_69
import FastProof229_70
import FastProof229_71
import FastProof229_72
import FastProof229_73
import FastProof229_74
import FastProof229_75
import FastProof229_76
import FastProof229_77
import FastProof229_78
import FastProof229_79
import FastProof229_80
import FastProof229_81
import FastProof229_82
import FastProof229_83
import FastProof229_84
import FastProof229_85
import FastProof229_86
import FastProof229_87
import FastProof229_88
import FastProof229_89
import FastProof229_90
import FastProof229_91
import FastProof229_92
import FastProof229_93
import FastProof229_94
import FastProof229_95
import FastProof229_96
import FastProof229_97
import FastProof229_98
import FastProof229_99
import FastProof229_100
import FastProof229_101
import FastProof229_102
import FastProof229_103
import FastProof229_104
import FastProof229_105
import FastProof229_106
import FastProof229_107
import FastProof229_108
import FastProof229_109
import FastProof229_110
import FastProof229_111
import FastProof229_112
import FastProof229_113

namespace A359009.FastOrder229
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices229 FastTree229
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 229).2=0)
    (H : ∀ i : Int,0<i→i<229→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<229)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 229 a b) :
    special a b c=true∨CutOrSingle 229 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤113 := by omega
  by_cases HB56 : a≤56
  · by_cases HB28 : a≤28
    · by_cases HB14 : a≤14
      · by_cases HB7 : a≤7
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof229_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof229_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · by_cases HB4 : a≤4
              · exact FastProof229_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB6 : a≤6
              · exact FastProof229_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · by_cases HB8 : a≤8
            · exact FastProof229_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof229_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · by_cases HB11 : a≤11
              · exact FastProof229_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof229_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB17 : a≤17
          · by_cases HB15 : a≤15
            · exact FastProof229_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof229_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · by_cases HB18 : a≤18
              · exact FastProof229_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof229_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB22 : a≤22
            · exact FastProof229_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof229_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · by_cases HB25 : a≤25
              · exact FastProof229_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof229_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB35 : a≤35
        · by_cases HB31 : a≤31
          · by_cases HB29 : a≤29
            · exact FastProof229_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof229_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · by_cases HB32 : a≤32
              · exact FastProof229_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof229_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof229_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof229_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · by_cases HB39 : a≤39
              · exact FastProof229_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof229_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof229_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof229_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof229_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof229_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof229_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof229_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · by_cases HB53 : a≤53
              · exact FastProof229_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof229_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB84 : a≤84
    · by_cases HB70 : a≤70
      · by_cases HB63 : a≤63
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof229_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof229_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · by_cases HB60 : a≤60
              · exact FastProof229_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof229_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB66 : a≤66
          · by_cases HB64 : a≤64
            · exact FastProof229_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof229_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · by_cases HB67 : a≤67
              · exact FastProof229_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof229_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB77 : a≤77
        · by_cases HB73 : a≤73
          · by_cases HB71 : a≤71
            · exact FastProof229_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof229_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · by_cases HB74 : a≤74
              · exact FastProof229_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof229_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof229_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof229_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · by_cases HB81 : a≤81
              · exact FastProof229_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof229_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB98 : a≤98
      · by_cases HB91 : a≤91
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof229_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof229_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · by_cases HB88 : a≤88
              · exact FastProof229_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof229_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB94 : a≤94
          · by_cases HB92 : a≤92
            · exact FastProof229_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof229_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB96 : a≤96
            · by_cases HB95 : a≤95
              · exact FastProof229_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB97 : a≤97
              · exact FastProof229_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB105 : a≤105
        · by_cases HB101 : a≤101
          · by_cases HB99 : a≤99
            · exact FastProof229_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof229_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB103 : a≤103
            · by_cases HB102 : a≤102
              · exact FastProof229_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB104 : a≤104
              · exact FastProof229_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB109 : a≤109
          · by_cases HB107 : a≤107
            · by_cases HB106 : a≤106
              · exact FastProof229_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB108 : a≤108
              · exact FastProof229_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB111 : a≤111
            · by_cases HB110 : a≤110
              · exact FastProof229_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB112 : a≤112
              · exact FastProof229_112.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof229_113.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder229
