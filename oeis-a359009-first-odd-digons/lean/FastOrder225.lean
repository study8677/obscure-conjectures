import FastProof225_1
import FastProof225_2
import FastProof225_3
import FastProof225_4
import FastProof225_5
import FastProof225_6
import FastProof225_7
import FastProof225_8
import FastProof225_9
import FastProof225_10
import FastProof225_11
import FastProof225_12
import FastProof225_13
import FastProof225_14
import FastProof225_15
import FastProof225_16
import FastProof225_17
import FastProof225_18
import FastProof225_19
import FastProof225_20
import FastProof225_21
import FastProof225_22
import FastProof225_23
import FastProof225_24
import FastProof225_25
import FastProof225_26
import FastProof225_27
import FastProof225_28
import FastProof225_29
import FastProof225_30
import FastProof225_31
import FastProof225_32
import FastProof225_33
import FastProof225_34
import FastProof225_35
import FastProof225_36
import FastProof225_37
import FastProof225_38
import FastProof225_39
import FastProof225_40
import FastProof225_41
import FastProof225_42
import FastProof225_43
import FastProof225_44
import FastProof225_45
import FastProof225_46
import FastProof225_47
import FastProof225_48
import FastProof225_49
import FastProof225_50
import FastProof225_51
import FastProof225_52
import FastProof225_53
import FastProof225_54
import FastProof225_55
import FastProof225_56
import FastProof225_57
import FastProof225_58
import FastProof225_59
import FastProof225_60
import FastProof225_61
import FastProof225_62
import FastProof225_63
import FastProof225_64
import FastProof225_65
import FastProof225_66
import FastProof225_67
import FastProof225_68
import FastProof225_69
import FastProof225_70
import FastProof225_71
import FastProof225_72
import FastProof225_73
import FastProof225_74
import FastProof225_75
import FastProof225_76
import FastProof225_77
import FastProof225_78
import FastProof225_79
import FastProof225_80
import FastProof225_81
import FastProof225_82
import FastProof225_83
import FastProof225_84
import FastProof225_85
import FastProof225_86
import FastProof225_87
import FastProof225_88
import FastProof225_89
import FastProof225_90
import FastProof225_91
import FastProof225_92
import FastProof225_93
import FastProof225_94
import FastProof225_95
import FastProof225_96
import FastProof225_97
import FastProof225_98
import FastProof225_99
import FastProof225_100
import FastProof225_101
import FastProof225_102
import FastProof225_103
import FastProof225_104
import FastProof225_105
import FastProof225_106
import FastProof225_107
import FastProof225_108
import FastProof225_109
import FastProof225_110
import FastProof225_111

namespace A359009.FastOrder225
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices225 FastTree225
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 225).2=0)
    (H : ∀ i : Int,0<i→i<225→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<225)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 225 a b) :
    special a b c=true∨CutOrSingle 225 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤111 := by omega
  by_cases HB55 : a≤55
  · by_cases HB27 : a≤27
    · by_cases HB13 : a≤13
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof225_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof225_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof225_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof225_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof225_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof225_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · by_cases HB10 : a≤10
              · exact FastProof225_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB12 : a≤12
              · exact FastProof225_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB20 : a≤20
        · by_cases HB16 : a≤16
          · by_cases HB14 : a≤14
            · exact FastProof225_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof225_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · by_cases HB17 : a≤17
              · exact FastProof225_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof225_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB21 : a≤21
            · exact FastProof225_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof225_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · by_cases HB24 : a≤24
              · exact FastProof225_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof225_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB41 : a≤41
      · by_cases HB34 : a≤34
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof225_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof225_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · by_cases HB31 : a≤31
              · exact FastProof225_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof225_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB35 : a≤35
            · exact FastProof225_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof225_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · by_cases HB38 : a≤38
              · exact FastProof225_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof225_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB48 : a≤48
        · by_cases HB44 : a≤44
          · by_cases HB42 : a≤42
            · exact FastProof225_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof225_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · by_cases HB45 : a≤45
              · exact FastProof225_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof225_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB49 : a≤49
            · exact FastProof225_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof225_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · by_cases HB52 : a≤52
              · exact FastProof225_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof225_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB83 : a≤83
    · by_cases HB69 : a≤69
      · by_cases HB62 : a≤62
        · by_cases HB58 : a≤58
          · by_cases HB56 : a≤56
            · exact FastProof225_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof225_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB60 : a≤60
            · by_cases HB59 : a≤59
              · exact FastProof225_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB61 : a≤61
              · exact FastProof225_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB65 : a≤65
          · by_cases HB63 : a≤63
            · exact FastProof225_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB64 : a≤64
              · exact FastProof225_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB67 : a≤67
            · by_cases HB66 : a≤66
              · exact FastProof225_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB68 : a≤68
              · exact FastProof225_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB76 : a≤76
        · by_cases HB72 : a≤72
          · by_cases HB70 : a≤70
            · exact FastProof225_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB71 : a≤71
              · exact FastProof225_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB74 : a≤74
            · by_cases HB73 : a≤73
              · exact FastProof225_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB75 : a≤75
              · exact FastProof225_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB79 : a≤79
          · by_cases HB77 : a≤77
            · exact FastProof225_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB78 : a≤78
              · exact FastProof225_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB81 : a≤81
            · by_cases HB80 : a≤80
              · exact FastProof225_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB82 : a≤82
              · exact FastProof225_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB97 : a≤97
      · by_cases HB90 : a≤90
        · by_cases HB86 : a≤86
          · by_cases HB84 : a≤84
            · exact FastProof225_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB85 : a≤85
              · exact FastProof225_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB88 : a≤88
            · by_cases HB87 : a≤87
              · exact FastProof225_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB89 : a≤89
              · exact FastProof225_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB93 : a≤93
          · by_cases HB91 : a≤91
            · exact FastProof225_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB92 : a≤92
              · exact FastProof225_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB95 : a≤95
            · by_cases HB94 : a≤94
              · exact FastProof225_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB96 : a≤96
              · exact FastProof225_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB104 : a≤104
        · by_cases HB100 : a≤100
          · by_cases HB98 : a≤98
            · exact FastProof225_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB99 : a≤99
              · exact FastProof225_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB102 : a≤102
            · by_cases HB101 : a≤101
              · exact FastProof225_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB103 : a≤103
              · exact FastProof225_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB107 : a≤107
          · by_cases HB105 : a≤105
            · exact FastProof225_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB106 : a≤106
              · exact FastProof225_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB109 : a≤109
            · by_cases HB108 : a≤108
              · exact FastProof225_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB110 : a≤110
              · exact FastProof225_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof225_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder225
