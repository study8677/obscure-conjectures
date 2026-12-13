import FastProof223_1
import FastProof223_2
import FastProof223_3
import FastProof223_4
import FastProof223_5
import FastProof223_6
import FastProof223_7
import FastProof223_8
import FastProof223_9
import FastProof223_10
import FastProof223_11
import FastProof223_12
import FastProof223_13
import FastProof223_14
import FastProof223_15
import FastProof223_16
import FastProof223_17
import FastProof223_18
import FastProof223_19
import FastProof223_20
import FastProof223_21
import FastProof223_22
import FastProof223_23
import FastProof223_24
import FastProof223_25
import FastProof223_26
import FastProof223_27
import FastProof223_28
import FastProof223_29
import FastProof223_30
import FastProof223_31
import FastProof223_32
import FastProof223_33
import FastProof223_34
import FastProof223_35
import FastProof223_36
import FastProof223_37
import FastProof223_38
import FastProof223_39
import FastProof223_40
import FastProof223_41
import FastProof223_42
import FastProof223_43
import FastProof223_44
import FastProof223_45
import FastProof223_46
import FastProof223_47
import FastProof223_48
import FastProof223_49
import FastProof223_50
import FastProof223_51
import FastProof223_52
import FastProof223_53
import FastProof223_54
import FastProof223_55
import FastProof223_56
import FastProof223_57
import FastProof223_58
import FastProof223_59
import FastProof223_60
import FastProof223_61
import FastProof223_62
import FastProof223_63
import FastProof223_64
import FastProof223_65
import FastProof223_66
import FastProof223_67
import FastProof223_68
import FastProof223_69
import FastProof223_70
import FastProof223_71
import FastProof223_72
import FastProof223_73
import FastProof223_74
import FastProof223_75
import FastProof223_76
import FastProof223_77
import FastProof223_78
import FastProof223_79
import FastProof223_80
import FastProof223_81
import FastProof223_82
import FastProof223_83
import FastProof223_84
import FastProof223_85
import FastProof223_86
import FastProof223_87
import FastProof223_88
import FastProof223_89
import FastProof223_90
import FastProof223_91
import FastProof223_92
import FastProof223_93
import FastProof223_94
import FastProof223_95
import FastProof223_96
import FastProof223_97
import FastProof223_98
import FastProof223_99
import FastProof223_100
import FastProof223_101
import FastProof223_102
import FastProof223_103
import FastProof223_104
import FastProof223_105
import FastProof223_106
import FastProof223_107
import FastProof223_108
import FastProof223_109
import FastProof223_110

namespace A359009.FastOrder223
open Lean.Grind Std A401089 ComplexPair OrderedRing OrderedCircle SupportFourier
open PhasePowersReplay FixedIntervalRecovery FixedPairReplay CanonicalRowReplay CanonicalRunReplay Vertices223 FastTree223
set_option maxHeartbeats 2000000
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
theorem all_reduced (P : Int→R×R) (O : P 0=(1,0))
    (A : ∀ i j,P (i+j)=cmul (P i) (P j))
    (U : normSq (P 1).1 (P 1).2=1) (Z : (P 223).2=0)
    (H : ∀ i : Int,0<i→i<223→0<(P i).2)
    (a b c : Nat) (La : 0<a) (ab : a<b) (bc : b<c) (cn : c<223)
    (lc : firstLabel a b≤c) (uc : c<pastLabel 223 a b) :
    special a b c=true∨CutOrSingle 223 (fun i=>asPoint (P (2*(i:Int)))) a b c := by
  have V := supports P O A U Z H
  unfold firstLabel at lc
  unfold pastLabel at uc
  have HA : a≤110 := by omega
  by_cases HB55 : a≤55
  · by_cases HB27 : a≤27
    · by_cases HB13 : a≤13
      · by_cases HB6 : a≤6
        · by_cases HB3 : a≤3
          · by_cases HB1 : a≤1
            · exact FastProof223_1.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB2 : a≤2
              · exact FastProof223_2.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_3.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB4 : a≤4
            · exact FastProof223_4.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB5 : a≤5
              · exact FastProof223_5.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_6.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB9 : a≤9
          · by_cases HB7 : a≤7
            · exact FastProof223_7.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB8 : a≤8
              · exact FastProof223_8.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_9.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB11 : a≤11
            · by_cases HB10 : a≤10
              · exact FastProof223_10.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_11.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB12 : a≤12
              · exact FastProof223_12.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_13.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB20 : a≤20
        · by_cases HB16 : a≤16
          · by_cases HB14 : a≤14
            · exact FastProof223_14.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB15 : a≤15
              · exact FastProof223_15.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_16.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB18 : a≤18
            · by_cases HB17 : a≤17
              · exact FastProof223_17.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_18.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB19 : a≤19
              · exact FastProof223_19.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_20.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB23 : a≤23
          · by_cases HB21 : a≤21
            · exact FastProof223_21.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB22 : a≤22
              · exact FastProof223_22.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_23.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB25 : a≤25
            · by_cases HB24 : a≤24
              · exact FastProof223_24.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_25.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB26 : a≤26
              · exact FastProof223_26.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_27.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB41 : a≤41
      · by_cases HB34 : a≤34
        · by_cases HB30 : a≤30
          · by_cases HB28 : a≤28
            · exact FastProof223_28.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB29 : a≤29
              · exact FastProof223_29.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_30.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB32 : a≤32
            · by_cases HB31 : a≤31
              · exact FastProof223_31.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_32.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB33 : a≤33
              · exact FastProof223_33.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_34.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB37 : a≤37
          · by_cases HB35 : a≤35
            · exact FastProof223_35.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB36 : a≤36
              · exact FastProof223_36.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_37.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB39 : a≤39
            · by_cases HB38 : a≤38
              · exact FastProof223_38.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_39.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB40 : a≤40
              · exact FastProof223_40.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_41.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB48 : a≤48
        · by_cases HB44 : a≤44
          · by_cases HB42 : a≤42
            · exact FastProof223_42.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB43 : a≤43
              · exact FastProof223_43.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_44.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB46 : a≤46
            · by_cases HB45 : a≤45
              · exact FastProof223_45.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_46.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB47 : a≤47
              · exact FastProof223_47.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_48.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB51 : a≤51
          · by_cases HB49 : a≤49
            · exact FastProof223_49.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB50 : a≤50
              · exact FastProof223_50.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_51.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB53 : a≤53
            · by_cases HB52 : a≤52
              · exact FastProof223_52.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_53.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB54 : a≤54
              · exact FastProof223_54.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_55.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
  · by_cases HB82 : a≤82
    · by_cases HB68 : a≤68
      · by_cases HB61 : a≤61
        · by_cases HB58 : a≤58
          · by_cases HB56 : a≤56
            · exact FastProof223_56.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB57 : a≤57
              · exact FastProof223_57.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_58.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB59 : a≤59
            · exact FastProof223_59.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB60 : a≤60
              · exact FastProof223_60.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_61.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB64 : a≤64
          · by_cases HB62 : a≤62
            · exact FastProof223_62.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB63 : a≤63
              · exact FastProof223_63.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_64.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB66 : a≤66
            · by_cases HB65 : a≤65
              · exact FastProof223_65.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_66.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB67 : a≤67
              · exact FastProof223_67.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_68.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB75 : a≤75
        · by_cases HB71 : a≤71
          · by_cases HB69 : a≤69
            · exact FastProof223_69.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB70 : a≤70
              · exact FastProof223_70.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_71.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB73 : a≤73
            · by_cases HB72 : a≤72
              · exact FastProof223_72.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_73.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB74 : a≤74
              · exact FastProof223_74.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_75.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB78 : a≤78
          · by_cases HB76 : a≤76
            · exact FastProof223_76.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB77 : a≤77
              · exact FastProof223_77.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_78.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB80 : a≤80
            · by_cases HB79 : a≤79
              · exact FastProof223_79.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_80.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB81 : a≤81
              · exact FastProof223_81.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_82.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
    · by_cases HB96 : a≤96
      · by_cases HB89 : a≤89
        · by_cases HB85 : a≤85
          · by_cases HB83 : a≤83
            · exact FastProof223_83.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB84 : a≤84
              · exact FastProof223_84.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_85.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB87 : a≤87
            · by_cases HB86 : a≤86
              · exact FastProof223_86.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_87.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB88 : a≤88
              · exact FastProof223_88.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_89.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB92 : a≤92
          · by_cases HB90 : a≤90
            · exact FastProof223_90.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB91 : a≤91
              · exact FastProof223_91.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_92.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB94 : a≤94
            · by_cases HB93 : a≤93
              · exact FastProof223_93.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_94.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB95 : a≤95
              · exact FastProof223_95.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_96.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
      · by_cases HB103 : a≤103
        · by_cases HB99 : a≤99
          · by_cases HB97 : a≤97
            · exact FastProof223_97.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB98 : a≤98
              · exact FastProof223_98.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_99.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB101 : a≤101
            · by_cases HB100 : a≤100
              · exact FastProof223_100.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_101.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB102 : a≤102
              · exact FastProof223_102.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_103.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
        · by_cases HB106 : a≤106
          · by_cases HB104 : a≤104
            · exact FastProof223_104.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB105 : a≤105
              · exact FastProof223_105.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_106.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
          · by_cases HB108 : a≤108
            · by_cases HB107 : a≤107
              · exact FastProof223_107.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_108.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
            · by_cases HB109 : a≤109
              · exact FastProof223_109.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
              · exact FastProof223_110.certified _ V a b c (by omega) (by omega) ab bc cn lc uc
end A359009.FastOrder223
