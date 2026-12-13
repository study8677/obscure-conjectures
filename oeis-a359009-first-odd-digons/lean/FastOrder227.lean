import FastProof227_1
import FastProof227_2
import FastProof227_3
import FastProof227_4
import FastProof227_5
import FastProof227_6
import FastProof227_7
import FastProof227_8
import FastProof227_9
import FastProof227_10
import FastProof227_11
import FastProof227_12
import FastProof227_13
import FastProof227_14
import FastProof227_15
import FastProof227_16
import FastProof227_17
import FastProof227_18
import FastProof227_19
import FastProof227_20
import FastProof227_21
import FastProof227_22
import FastProof227_23
import FastProof227_24
import FastProof227_25
import FastProof227_26
import FastProof227_27
import FastProof227_28
import FastProof227_29
import FastProof227_30
import FastProof227_31
import FastProof227_32
import FastProof227_33
import FastProof227_34
import FastProof227_35
import FastProof227_36
import FastProof227_37
import FastProof227_38
import FastProof227_39
import FastProof227_40
import FastProof227_41
import FastProof227_42
import FastProof227_43
import FastProof227_44
import FastProof227_45
import FastProof227_46
import FastProof227_47
import FastProof227_48
import FastProof227_49
import FastProof227_50
import FastProof227_51
import FastProof227_52
import FastProof227_53
import FastProof227_54
import FastProof227_55
import FastProof227_56
import FastProof227_57
import FastProof227_58
import FastProof227_59
import FastProof227_60
import FastProof227_61
import FastProof227_62
import FastProof227_63
import FastProof227_64
import FastProof227_65
import FastProof227_66
import FastProof227_67
import FastProof227_68
import FastProof227_69
import FastProof227_70
import FastProof227_71
import FastProof227_72
import FastProof227_73
import FastProof227_74
import FastProof227_75
import FastProof227_76
import FastProof227_77
import FastProof227_78
import FastProof227_79
import FastProof227_80
import FastProof227_81
import FastProof227_82
import FastProof227_83
import FastProof227_84
import FastProof227_85
import FastProof227_86
import FastProof227_87
import FastProof227_88
import FastProof227_89
import FastProof227_90
import FastProof227_91
import FastProof227_92
import FastProof227_93
import FastProof227_94
import FastProof227_95
import FastProof227_96
import FastProof227_97
import FastProof227_98
import FastProof227_99
import FastProof227_100
import FastProof227_101
import FastProof227_102
import FastProof227_103
import FastProof227_104
import FastProof227_105
import FastProof227_106
import FastProof227_107
import FastProof227_108
import FastProof227_109
import FastProof227_110
import FastProof227_111
import FastProof227_112

namespace A359009.FastOrder227
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices227 FastTree227
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 227).2=0)
    (H : ∀ i : Int,0<i→i<227→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<227)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 227 a b) :
    special a b c=true∨CutOrSingle 227 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤112 := by omega
  by_cases HB56 : a≤56
  · by_cases HB28 : a≤28
    · by_cases HB14 : a≤14
      · by_cases HB7 : a≤7
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof227_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof227_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB5 : a≤5
            · by_cases HB4 : a≤4
              · exact FastProof227_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB6 : a≤6
              · exact FastProof227_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB10 : a≤10
          · by_cases HB8 : a≤8
            · exact FastProof227_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB9 : a≤9
              · exact FastProof227_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB12 : a≤12
            · by_cases HB11 : a≤11
              · exact FastProof227_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB13 : a≤13
              · exact FastProof227_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB21 : a≤21
        · by_cases HB17 : a≤17
          · by_cases HB15 : a≤15
            · exact FastProof227_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB16 : a≤16
              · exact FastProof227_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB19 : a≤19
            · by_cases HB18 : a≤18
              · exact FastProof227_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB20 : a≤20
              · exact FastProof227_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB24 : a≤24
          · by_cases HB22 : a≤22
            · exact FastProof227_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB23 : a≤23
              · exact FastProof227_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB26 : a≤26
            · by_cases HB25 : a≤25
              · exact FastProof227_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB27 : a≤27
              · exact FastProof227_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB42 : a≤42
      · by_cases HB35 : a≤35
        · by_cases HB31 : a≤31
          · by_cases HB29 : a≤29
            · exact FastProof227_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB30 : a≤30
              · exact FastProof227_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB33 : a≤33
            · by_cases HB32 : a≤32
              · exact FastProof227_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB34 : a≤34
              · exact FastProof227_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB38 : a≤38
          · by_cases HB36 : a≤36
            · exact FastProof227_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB37 : a≤37
              · exact FastProof227_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB40 : a≤40
            · by_cases HB39 : a≤39
              · exact FastProof227_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB41 : a≤41
              · exact FastProof227_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB49 : a≤49
        · by_cases HB45 : a≤45
          · by_cases HB43 : a≤43
            · exact FastProof227_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB44 : a≤44
              · exact FastProof227_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB47 : a≤47
            · by_cases HB46 : a≤46
              · exact FastProof227_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB48 : a≤48
              · exact FastProof227_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB52 : a≤52
          · by_cases HB50 : a≤50
            · exact FastProof227_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB51 : a≤51
              · exact FastProof227_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB54 : a≤54
            · by_cases HB53 : a≤53
              · exact FastProof227_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB55 : a≤55
              · exact FastProof227_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB84 : a≤84
    · by_cases HB70 : a≤70
      · by_cases HB63 : a≤63
        · by_cases HB59 : a≤59
          · by_cases HB57 : a≤57
            · exact FastProof227_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB58 : a≤58
              · exact FastProof227_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB61 : a≤61
            · by_cases HB60 : a≤60
              · exact FastProof227_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB62 : a≤62
              · exact FastProof227_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB66 : a≤66
          · by_cases HB64 : a≤64
            · exact FastProof227_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB65 : a≤65
              · exact FastProof227_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB68 : a≤68
            · by_cases HB67 : a≤67
              · exact FastProof227_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB69 : a≤69
              · exact FastProof227_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB77 : a≤77
        · by_cases HB73 : a≤73
          · by_cases HB71 : a≤71
            · exact FastProof227_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB72 : a≤72
              · exact FastProof227_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB75 : a≤75
            · by_cases HB74 : a≤74
              · exact FastProof227_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB76 : a≤76
              · exact FastProof227_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB80 : a≤80
          · by_cases HB78 : a≤78
            · exact FastProof227_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB79 : a≤79
              · exact FastProof227_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB82 : a≤82
            · by_cases HB81 : a≤81
              · exact FastProof227_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB83 : a≤83
              · exact FastProof227_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB98 : a≤98
      · by_cases HB91 : a≤91
        · by_cases HB87 : a≤87
          · by_cases HB85 : a≤85
            · exact FastProof227_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB86 : a≤86
              · exact FastProof227_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB89 : a≤89
            · by_cases HB88 : a≤88
              · exact FastProof227_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB90 : a≤90
              · exact FastProof227_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB94 : a≤94
          · by_cases HB92 : a≤92
            · exact FastProof227_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB93 : a≤93
              · exact FastProof227_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB96 : a≤96
            · by_cases HB95 : a≤95
              · exact FastProof227_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB97 : a≤97
              · exact FastProof227_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB105 : a≤105
        · by_cases HB101 : a≤101
          · by_cases HB99 : a≤99
            · exact FastProof227_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB100 : a≤100
              · exact FastProof227_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB103 : a≤103
            · by_cases HB102 : a≤102
              · exact FastProof227_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB104 : a≤104
              · exact FastProof227_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB108 : a≤108
          · by_cases HB106 : a≤106
            · exact FastProof227_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB107 : a≤107
              · exact FastProof227_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB110 : a≤110
            · by_cases HB109 : a≤109
              · exact FastProof227_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB111 : a≤111
              · exact FastProof227_111.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof227_112.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder227
